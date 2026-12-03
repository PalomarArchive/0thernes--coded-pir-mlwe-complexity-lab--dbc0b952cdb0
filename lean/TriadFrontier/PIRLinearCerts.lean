module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander S. Donahue

public import TriadFrontier.PIRCertificates

/-!
# Exact F_2 / F_3 Linear-Subspace Certificates for `h_uncond` (`T1i`, `CS-053`)

Zero-Mathlib, zero-`native_decide`, O(log N) balanced-tree kernel certificates proving:
1. All 23 explicit F_2/F_3 linear-subspace 4-variable rays match `subspaceRank4` of their
   generator matrices inside the Lean kernel (`checkLinRay4Exact_ok`).
2. All 24 canonical 4-marginal profiles of `h_uncond` decompose at common denominator `3`
   as nonnegative integer combinations of those 23 linear rays (`checkCanonDecomp4_ok`).
3. ALL 495 singleton 4-marginals (`C(12,4)`) and ALL 15 retrieval-object 4-marginals (`C(6,4)`)
   of `h_uncond` match `canonProf4` under an explicit S_4 coordinate permutation (`checkAll510Marg4_ok`).
4. ALL `C(6,5) = 6` five-object retrieval marginals of `{W1, W2, A1, A2, A3, A4}` in `h_uncond`
   decompose as exact nonnegative integer combinations of explicit F_2-linear subspace arrangements
   (`Core_W1` in F_2^8, `G1` in F_2^8, `G2` in F_2^12, and 1-dim Boolean rays; `checkAll6RetMarg5_ok`).
-/

namespace TriadFrontier.PIRLinearCerts

open TriadFrontier.PIRCertificates

@[expose] public section

/-- Exact Gaussian elimination rank over F_p (for p = 2 or 3 where every nonzero element is self-inverse!). -/
def matRankModP.go (p col fuel : Nat) (A : List (List Nat)) (rk : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → List (List Nat) → Nat → Nat)
    (fun _ _ rk => rk)
    (fun _ ih col A rk =>
      Option.casesOn (motive := fun _ => Nat) (A.find? (fun r => r.getD col 0 % p != 0))
        (ih (col + 1) A rk)
        (fun piv =>
          let pv := piv.getD col 0 % p
          let pivNorm := piv.map (fun x => (x * pv) % p)
          let rest := A.erase piv
          let elim := rest.map (fun r =>
            let f := r.getD col 0 % p
            if f == 0 then r
            else (r.zip pivNorm).map (fun ab => (ab.1 + p * p - (f * ab.2) % p) % p))
          ih (col + 1) elim (rk + 1)))
    fuel col A rk

def matRankModP (p : Nat) (rows : List (List Nat)) : Nat :=
  match rows with
  | [] => 0
  | r0 :: _ => matRankModP.go p 0 r0.length rows 0

/-- Exact subspace-arrangement rank profile on 4 subspaces over F_p (`mask ∈ 1..15`). -/
def subspaceRank4 (p : Nat) (subs : List (List (List Nat))) (mask : Nat) : Nat :=
  let s0 := if (mask &&& 1) != 0 then subs.getD 0 [] else []
  let s1 := if (mask &&& 2) != 0 then subs.getD 1 [] else []
  let s2 := if (mask &&& 4) != 0 then subs.getD 2 [] else []
  let s3 := if (mask &&& 8) != 0 then subs.getD 3 [] else []
  matRankModP p (s0 ++ s1 ++ s2 ++ s3)

/-- Exact subspace-arrangement rank profile on 5 subspaces over F_p (`mask ∈ 1..31`). -/
def subspaceRank5 (p : Nat) (subs : List (List (List Nat))) (mask : Nat) : Nat :=
  let s0 := if (mask &&& 1) != 0 then subs.getD 0 [] else []
  let s1 := if (mask &&& 2) != 0 then subs.getD 1 [] else []
  let s2 := if (mask &&& 4) != 0 then subs.getD 2 [] else []
  let s3 := if (mask &&& 8) != 0 then subs.getD 3 [] else []
  let s4 := if (mask &&& 16) != 0 then subs.getD 4 [] else []
  matRankModP p (s0 ++ s1 ++ s2 ++ s3 ++ s4)

/-- Recursive integer linear functional evaluator `∑_{j=1}^k c(j) * r(j)`. -/
def evalFuncGo (c : Nat → Int) (r : Nat → Nat) (n : Nat) : Int :=
  Nat.rec (0 : Int) (fun k ih => ih + c (k + 1) * Int.ofNat (r (k + 1))) n

/-- Evaluate a 4-variable integer linear functional `c` (on masks 1..15) on a rank function `r`. -/
def evalFunc4 (c : Nat → Int) (r : Nat → Nat) : Int :=
  evalFuncGo c r 15

/-- Evaluate a 5-variable integer linear functional `c` (on masks 1..31) on a rank function `r`. -/
def evalFunc5 (c : Nat → Int) (r : Nat → Nat) : Int :=
  evalFuncGo c r 31

/-- The 23 explicit F_2 / F_3 linear-subspace 4-variable arrangements spanning every 4-marginal of `h_uncond`. -/
def linRay4Spec : List (Nat × List (List (List Nat))) := [

  (2, [[], [], [], [[1]]]), -- ray 0: B1 (F_2)
  (2, [[], [], [[1]], []]), -- ray 1: B1 (F_2)
  (2, [[], [], [[1]], [[1]]]), -- ray 2: B2 (F_2)
  (2, [[], [[1]], [], []]), -- ray 3: B1 (F_2)
  (2, [[], [[1]], [], [[1]]]), -- ray 4: B2 (F_2)
  (2, [[], [[1, 0]], [[0, 1]], [[1, 1]]]), -- ray 5: U23_0 (F_2)
  (2, [[[1]], [], [], []]), -- ray 6: B1 (F_2)
  (2, [[[1]], [], [], [[1]]]), -- ray 7: B2 (F_2)
  (2, [[[1]], [], [[1]], []]), -- ray 8: B2 (F_2)
  (2, [[[1, 0]], [], [[0, 1]], [[1, 1]]]), -- ray 9: U23_0 (F_2)
  (2, [[[1]], [[1]], [], []]), -- ray 10: B2 (F_2)
  (2, [[[1, 1]], [[1, 1]], [[1, 0]], [[0, 1]]]), -- ray 11: U23_dup (F_2)
  (2, [[[1, 0]], [[0, 1]], [], [[1, 1]]]), -- ray 12: U23_0 (F_2)
  (2, [[[1, 1]], [[1, 0]], [[1, 1]], [[0, 1]]]), -- ray 13: U23_dup (F_2)
  (2, [[[1, 0]], [[0, 1]], [[1, 1]], []]), -- ray 14: U23_0 (F_2)
  (3, [[[1, 0]], [[0, 1]], [[1, 1]], [[1, 2]]]), -- ray 15: U24 (F_3)
  (2, [[[1, 0, 0]], [[0, 1, 0]], [[0, 0, 1]], [[1, 1, 1]]]), -- ray 16: U34 (F_2)
  (2, [[[1, 0, 1]], [[0, 1, 1]], [[0, 0, 1]], [[1, 0, 0], [0, 1, 0]]]), -- ray 17: R3_4 (F_2)
  (2, [[[1, 0, 1]], [[0, 1, 1]], [[1, 0, 0], [0, 1, 0]], [[0, 0, 1]]]), -- ray 18: R3_4 (F_2)
  (2, [[[0, 1, 0]], [[1, 0, 0], [0, 0, 1]], [[0, 0, 1]], [[1, 0, 0], [0, 1, 0]]]), -- ray 19: R3_pair2 (F_2)
  (2, [[[0, 1, 0]], [[1, 0, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0]], [[0, 0, 1]]]), -- ray 20: R3_pair2 (F_2)
  (2, [[[1, 0, 0], [0, 1, 0]], [[0, 0, 1]], [[0, 1, 0]], [[1, 0, 0], [0, 0, 1]]]), -- ray 21: R3_pair2 (F_2)
  (2, [[[1, 0, 0], [0, 1, 0]], [[0, 0, 1]], [[1, 0, 0], [0, 0, 1]], [[0, 1, 0]]]) -- ray 22: R3_pair2 (F_2)
]

def linRay4At (r k : Nat) : Nat :=
  let idx := r * 15 + k
  let _q := idx / 128; ((if _q < 1 then 0x1551555544451111111aaa5a5515555414505050515555540550055015554000 else (if _q < 2 then 0x7fba7a65aaa9a996a652a65aaa9a596a6a6525aaa9a9555151515aa999945551 else 0x3ffa7bb6ffeee9dbffa7eb9fffae9e7ffa7fa5fffee99)) / 2 ^ (2 * (idx % 128))) % 4

def canonProf4At (c k : Nat) : Nat :=
  let idx := c * 15 + k
  let _q := idx / 28; ((if _q < 6 then (if _q < 3 then (if _q < 1 then 0x4a1d12874301013868340d0d0341a341389c34270d0681a270d0681a1a06834 else (if _q < 2 then 0x511d0e8404e1a0d034340d068c251250e8943a180809c341a068681a0d16ca2 else 0x502013868340d0d0341a34144a23a288e87420270d0681a1a068345e2894474)) else (if _q < 4 then 0x4a1d0c040340d068e06030140c050281009c341a068681a0d1a0c06028180a0 else (if _q < 5 then 0x30100d0341a30140a040250c07420250e860201a068345a2d100804a1d0c040 else 0x340d068c95a28100a23a1d080943a18080681a0d180a05020144743a1012874))) else (if _q < 9 then (if _q < 7 then 0x1a34968b440288e87420288e874201a06834602814080511d0e840511d0e840 else (if _q < 8 then 0x8040200c05028100c05028100681a0d1acb45a20144743a10144743a100d034 else 0x40281007420281007420180803460301408050200e84040200c040301006900)) else (if _q < 11 then (if _q < 10 then 0x401d080a0401d08060200d180c05020140803a10140803a100c0401a28100a0 else 0x202810074201d0803450201408050200e84050200e8403a10068e0602d100a0) else (if _q < 12 then 0x4020080802010100804020100804010100804010100402038180b4402d10074 else 0x8030180806020100406020100404010080c06030100c0402008080)))) / 2 ^ (9 * (idx % 28))) % 512

def perm4At (pi j : Nat) : Nat :=
  let idx := pi * 4 + j
  (0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4 / 2 ^ (2 * idx)) % 4

def permMask4 (pi m : Nat) : Nat :=
  let b0 := if (m &&& 1) != 0 then (1 <<< perm4At pi 0) else 0
  let b1 := if (m &&& 2) != 0 then (1 <<< perm4At pi 1) else 0
  let b2 := if (m &&& 4) != 0 then (1 <<< perm4At pi 2) else 0
  let b3 := if (m &&& 8) != 0 then (1 <<< perm4At pi 3) else 0
  b0 ||| b1 ||| b2 ||| b3

/-- Kernel-certified exact F_2 / F_3 rank verification of all 23 linear rays (`23 × 15 = 345` ranks). -/
def checkLinRay4Exact : Bool :=
  allBelow 23 fun r =>
    let spec := linRay4Spec.getD r (2, [])
    allBelow 15 fun k =>
      subspaceRank4 spec.1 spec.2 (k + 1) == linRay4At r k

theorem checkLinRay4Exact_ok : checkLinRay4Exact = true := by decide

/-- Exact nonnegative integer decomposition `(rayIdx, weight3)` at common denominator `3`
    for all 24 canonical 4-marginal profiles of `h_uncond`. -/
def canonDecomp4 : List (List (Nat × Nat)) := [

  [(0, 156), (1, 156), (3, 156), (6, 156)],
  [(0, 78), (1, 102), (3, 102), (5, 18), (6, 60), (7, 60), (16, 36)],
  [(0, 114), (1, 138), (3, 138), (5, 18), (6, 96), (7, 60)],
  [(0, 96), (1, 78), (3, 78), (6, 78), (16, 60), (17, 18)],
  [(0, 156), (1, 138), (3, 138), (6, 138), (17, 18)],
  [(0, 156), (1, 48), (2, 60), (3, 48), (4, 60), (6, 48), (7, 60), (16, 48)],
  [(0, 204), (1, 96), (2, 60), (3, 96), (4, 60), (6, 96), (7, 60)],
  [(0, 96), (1, 96), (3, 156), (7, 60), (8, 60), (9, 36)],
  [(0, 132), (1, 132), (3, 96), (4, 60), (6, 96), (8, 60)],
  [(0, 132), (1, 90), (3, 96), (5, 42), (6, 96), (8, 42), (13, 18)],
  [(0, 159), (1, 117), (3, 123), (6, 63), (8, 60), (12, 18), (16, 15)],
  [(0, 90), (1, 90), (3, 96), (5, 24), (6, 96), (9, 24), (17, 18), (18, 18)],
  [(0, 144), (1, 144), (3, 90), (6, 90), (12, 18), (14, 18), (16, 30)],
  [(0, 156), (1, 156), (3, 102), (6, 102), (12, 18), (14, 18), (16, 18)],
  [(0, 192), (1, 192), (5, 36), (9, 36), (19, 20), (20, 20), (21, 20), (22, 20)],
  [(0, 192), (1, 96), (3, 96), (8, 60), (10, 60), (14, 36)],
  [(5, 132), (6, 96), (11, 60)],
  [(0, 96), (1, 96), (3, 96), (9, 60), (10, 60), (16, 36)],
  [(0, 192), (1, 192), (3, 132), (6, 96), (10, 60)],
  [(5, 132), (6, 96), (15, 60)],
  [(0, 192), (1, 132), (3, 132), (6, 96), (14, 60)],
  [(15, 192)],
  [(0, 192), (14, 192)],
  [(0, 192), (1, 192), (3, 192), (6, 192)]
]

def sumDecomp4 (terms : List (Nat × Nat)) (k : Nat) : Nat :=
  terms.foldl (fun acc tw => acc + tw.2 * linRay4At tw.1 k) 0

def checkCanonDecomp4 : Bool :=
  allBelow 24 fun p =>
    let terms := canonDecomp4.getD p []
    allBelow 15 fun k =>
      3 * canonProf4At p k == sumDecomp4 terms k

theorem checkCanonDecomp4_ok : checkCanonDecomp4 = true := by decide

/-- 4-marginal of `hUncond` on four 12-bit variable masks. -/
def hUncondMarg4 (m0 m1 m2 m3 mask : Nat) : Nat :=
  let u0 := if (mask &&& 1) != 0 then m0 else 0
  let u1 := if (mask &&& 2) != 0 then m1 else 0
  let u2 := if (mask &&& 4) != 0 then m2 else 0
  let u3 := if (mask &&& 8) != 0 then m3 else 0
  hUncond (u0 ||| u1 ||| u2 ||| u3)

/-- The 6 retrieval objects `{W1, W2, A0, A1, A2, A3}` as 12-bit masks. -/
def retObjMask (j : Nat) : Nat :=
  match j with
  | 0 => 15
  | 1 => 240
  | 2 => 256
  | 3 => 512
  | 4 => 1024
  | _ => 2048

def sing495Quad (idx : Nat) : Nat :=
  let _q := idx / 16; ((if _q < 15 then (if _q < 7 then (if _q < 3 then (if _q < 1 then 0x13a013901380137013601350134012b012a0129012801270126012501240123 else (if _q < 2 then 0x1680167015b015a0159015801570156014b014a01490148014701460145013b else 0x2360235023401ab019b019a018b018a0189017b017a01790178016b016a0169)) else (if _q < 5 then (if _q < 4 then 0x259025802570256024b024a02490248024702460245023b023a023902380237 else 0x29b029a028b028a0289027b027a02790278026b026a026902680267025b025a) else (if _q < 6 then 0x3680367035b035a0359035803570356034b034a0349034803470346034502ab else 0x4580457045603ab039b039a038b038a0389037b037a03790378036b036a0369))) else (if _q < 11 then (if _q < 9 then (if _q < 8 then 0x49a048b048a0489047b047a04790478046b046a046904680467045b045a0459 else 0x59b059a058b058a0589057b057a05790578056b056a05690568056704ab049b) else (if _q < 10 then 0x79b079a078b078a078906ab069b069a068b068a0689067b067a0679067805ab else 0x124712461245123b123a12391238123712361235123409ab08ab089b089a07ab)) else (if _q < 13 then (if _q < 12 then 0x1278126b126a126912681267125b125a1259125812571256124b124a12491248 else 0x134b134a1349134813471346134512ab129b129a128b128a1289127b127a1279) else (if _q < 14 then 0x1389137b137a13791378136b136a136913681367135b135a1359135813571356 else 0x146b146a146914681467145b145a145914581457145613ab139b139a138b138a)))) else (if _q < 23 then (if _q < 19 then (if _q < 17 then (if _q < 16 then 0x1578156b156a15691568156714ab149b149a148b148a1489147b147a14791478 else 0x168b168a1689167b167a1679167815ab159b159a158b158a1589157b157a1579) else (if _q < 18 then 0x23472346234519ab18ab189b189a17ab179b179a178b178a178916ab169b169a else 0x2378236b236a236923682367235b235a2359235823572356234b234a23492348)) else (if _q < 21 then (if _q < 20 then 0x2467245b245a245924582457245623ab239b239a238b238a2389237b237a2379 else 0x2568256724ab249b249a248b248a2489247b247a24792478246b246a24692468) else (if _q < 22 then 0x267a2679267825ab259b259a258b258a2589257b257a25792578256b256a2569 else 0x28ab289b289a27ab279b279a278b278a278926ab269b269a268b268a2689267b))) else (if _q < 27 then (if _q < 25 then (if _q < 24 then 0x347b347a34793478346b346a346934683467345b345a345934583457345629ab else 0x3589357b357a35793578356b356a35693568356734ab349b349a348b348a3489) else (if _q < 26 then 0x378936ab369b369a368b368a3689367b367a3679367835ab359b359a358b358a else 0x45794578456b456a45694568456739ab38ab389b389a37ab379b379a378b378a)) else (if _q < 29 then (if _q < 28 then 0x469a468b468a4689467b467a4679467845ab459b459a458b458a4589457b457a else 0x567b567a5679567849ab48ab489b489a47ab479b479a478b478a478946ab469b) else (if _q < 30 then 0x59ab58ab589b589a57ab579b579a578b578a578956ab569b569a568b568a5689 else 0x89ab79ab78ab789b789a69ab68ab689b689a67ab679b679a678b678a6789))))) / 2 ^ (16 * (idx % 16))) % 65536

def sing495Cert (idx : Nat) : Nat :=
  let _q := idx / 25; ((if _q < 10 then (if _q < 5 then (if _q < 2 then (if _q < 1 then 0x2287c9f27117b8a2288a1967699464a1084210841da6599464a1084210841f8 else 0x1928421084210460e93a4e83a0d06b9f2711c27c9ae711c28a1f27c97d70a28) else (if _q < 3 then 0x1ae711f2709f25f5f270a287c9c46b9c28a2287c9c47c97b8a2288a196651da else (if _q < 4 then 0x1c2711ae7c9c28a1c47c9ae70a288a1c47c9f25ee288a2283a5183bce8340e8 else 0xb8719f57d57a7d5c67d57a865f57d5c65ea19864ef3bd18340e83a17d7c9f2))) else (if _q < 7 then (if _q < 6 then 0x100719c47d5aa4c10140500400d0719f5711aa7d5c6711aa86548521482e0b8 else 0x2288a1966519276a108421084051084210850741d3034100401014c107400d0) else (if _q < 8 then 0xe8341183bcee6b9c4709f27c97d709f28a1f27117b7ca288a1f2711c26ba28 else (if _q < 9 then 0x1183b97d7c9c27c9c46b9c27ca28711f25edf28a228711f2709ae8a2288a0e9 else 0x1304010040501345c67d5aa711f5719aa712197d5f55edc4866193bcd03a0ef)))) else (if _q < 15 then (if _q < 12 then (if _q < 11 then 0x101400d04c107419c6711aa7d5482e0b8521482f9c67d57a7d5f57197a7d619 else 0x1f28a1c4709ae7ca288a1c4709f26ba288a2280845109c2741cd0401074c106) else (if _q < 13 then 0x1c47d57b7d5c4865f56a9c671219864d03bcee3bcee4617d709f27c9c45edf2 else (if _q < 14 then 0x1f5401013453041907719aa711f57d57b711f5865004c106404d1405c66a9f5 else 0x1aa7d5c6712198642709c510b4d041d0641d064c0b8520be520be521c65e9f5))) else (if _q < 17 then (if _q < 16 then 0x1075edf5711f56a9c6711f58650641930345014057b7d5f5711aa719f571219 else 0x2d0b42d144be2f9482f948520d141907419074c17b711f57d5063450141930) else (if _q < 18 then 0xe9460ef3a0d03a196651da649183a4e93a0e83419676994649da65994649f8 else (if _q < 19 then 0xd03a0ef460ee3a4e8341183bcee65994649da1a4390e4393bcef460d03a0e8 else 0x45114451a43f0fc69114d03bcee3bcee460391a43f0fcef))))) / 2 ^ (10 * (idx % 25))) % 1024

def ret15Quad (idx : Nat) : Nat :=
  (0x23454d1524548d52340d1424508d4234051413504d01250490123 / 2 ^ (14 * idx)) % 16384

def ret15Cert (idx : Nat) : Nat :=
  (0x132994ca65028140a06c160b0582c160 / 2 ^ (9 * idx)) % 512

/-- Balanced O(log N)-depth range check (`∀ i ∈ [lo, hi), p i = true`), avoiding `maxRecDepth`! -/
def allBelowRangeGo : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _ => true
  | fuel + 1, lo, hi, p =>
    if hi ≤ lo then true
    else if lo + 1 == hi then p lo
    else
      let mid := (lo + hi) / 2
      allBelowRangeGo fuel lo mid p && allBelowRangeGo fuel mid hi p

def allBelowRange (lo hi : Nat) (p : Nat → Bool) : Bool :=
  allBelowRangeGo 12 lo hi p

/-- Check a contiguous slice `[lo, hi)` of the 495 singleton 4-marginals of `h_uncond`. -/
def checkSingMarg4Slice (lo hi : Nat) : Bool :=
  allBelowRange lo hi fun idx =>
    let q := sing495Quad idx
    let v0 := (q >>> 12) &&& 15
    let v1 := (q >>> 8) &&& 15
    let v2 := (q >>> 4) &&& 15
    let v3 := q &&& 15
    let cp := sing495Cert idx
    let ci := cp / 24
    let pi := cp % 24
    allBelow 15 fun k =>
      hUncondMarg4 (1 <<< v0) (1 <<< v1) (1 <<< v2) (1 <<< v3) (permMask4 pi (k + 1)) == canonProf4At ci k

/-- Check all 15 retrieval-object 4-marginals of `h_uncond`. -/
def checkRet15Marg4 : Bool :=
  allBelow 15 fun idx =>
    let q := ret15Quad idx
    let v0 := (q >>> 12) &&& 15
    let v1 := (q >>> 8) &&& 15
    let v2 := (q >>> 4) &&& 15
    let v3 := q &&& 15
    let cp := ret15Cert idx
    let ci := cp / 24
    let pi := cp % 24
    allBelow 15 fun k =>
      hUncondMarg4 (retObjMask v0) (retObjMask v1) (retObjMask v2) (retObjMask v3) (permMask4 pi (k + 1)) == canonProf4At ci k

/-- Kernel-certified exact check of ALL 495 singleton 4-marginals and ALL 15 retrieval 4-marginals
    (510 four-marginals × 15 nonempty masks = 7,650 exact identities) against `canonProf4At`! -/
def checkAll510Marg4 : Bool :=
  checkSingMarg4Slice 0 100 &&
  checkSingMarg4Slice 100 200 &&
  checkSingMarg4Slice 200 300 &&
  checkSingMarg4Slice 300 400 &&
  checkSingMarg4Slice 400 495 &&
  checkRet15Marg4

theorem checkSingMarg4Slice_0_100 : checkSingMarg4Slice 0 100 = true := by decide
theorem checkSingMarg4Slice_100_200 : checkSingMarg4Slice 100 200 = true := by decide
theorem checkSingMarg4Slice_200_300 : checkSingMarg4Slice 200 300 = true := by decide
theorem checkSingMarg4Slice_300_400 : checkSingMarg4Slice 300 400 = true := by decide
theorem checkSingMarg4Slice_400_495 : checkSingMarg4Slice 400 495 = true := by decide
theorem checkRet15Marg4_ok : checkRet15Marg4 = true := by decide

theorem checkAll510Marg4_ok : checkAll510Marg4 = true := by
  unfold checkAll510Marg4
  rw [checkSingMarg4Slice_0_100, checkSingMarg4Slice_100_200,
      checkSingMarg4Slice_200_300, checkSingMarg4Slice_300_400,
      checkSingMarg4Slice_400_495, checkRet15Marg4_ok]
  rfl

/-- Verify `sing495Quad` enumerates all 495 strictly ordered quadruples `0 ≤ a < b < c < d < 12`
    and `ret15Quad` enumerates all 15 strictly ordered quadruples `0 ≤ a < b < c < d < 6`. -/
def checkQuadEnum495and15 : Bool :=
  let okS := allBelowRange 0 494 fun idx => sing495Quad idx < sing495Quad (idx + 1)
  let okSb := allBelowRange 0 495 fun idx =>
    let q := sing495Quad idx
    let v0 := (q >>> 12) &&& 15; let v1 := (q >>> 8) &&& 15
    let v2 := (q >>> 4) &&& 15; let v3 := q &&& 15
    v0 < v1 && v1 < v2 && v2 < v3 && v3 < 12
  let okR := allBelow 14 fun idx => ret15Quad idx < ret15Quad (idx + 1)
  let okRb := allBelow 15 fun idx =>
    let q := ret15Quad idx
    let v0 := (q >>> 12) &&& 15; let v1 := (q >>> 8) &&& 15
    let v2 := (q >>> 4) &&& 15; let v3 := q &&& 15
    v0 < v1 && v1 < v2 && v2 < v3 && v3 < 6
  okS && okSb && okR && okRb

theorem checkQuadEnum495and15_ok : checkQuadEnum495and15 = true := by decide

/-! ### Exact F_2-Linear Subspace Realizations of ALL 6 Five-Object Retrieval Marginals -/

def hUncondMarg5 (m0 m1 m2 m3 m4 mask : Nat) : Nat :=
  let u0 := if (mask &&& 1) != 0 then m0 else 0
  let u1 := if (mask &&& 2) != 0 then m1 else 0
  let u2 := if (mask &&& 4) != 0 then m2 else 0
  let u3 := if (mask &&& 8) != 0 then m3 else 0
  let u4 := if (mask &&& 16) != 0 then m4 else 0
  hUncond (u0 ||| u1 ||| u2 ||| u3 ||| u4)

def boolSing5Subs (i : Nat) : List (List (List Nat)) :=
  (List.range 5).map (fun k => if k == i then [[1]] else [])

def boolPair5Subs (i j : Nat) : List (List (List Nat)) :=
  (List.range 5).map (fun k => if k == i || k == j then [[1]] else [])

def coreW1Subs : List (List (List Nat)) :=
  [[[0, 0, 1, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 0, 1]], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]], [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]]

def gadgetG1Subs : List (List (List Nat)) :=
  [[[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1]], [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 1]]]

def gadgetG2Subs : List (List (List Nat)) :=
  [[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]], [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1]], [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0]]]

def ret5DecompW1 (mask : Nat) : Nat :=
  16 * subspaceRank5 2 coreW1Subs mask
  + 20 * (subspaceRank5 2 (boolPair5Subs 0 1) mask
        + subspaceRank5 2 (boolPair5Subs 0 2) mask
        + subspaceRank5 2 (boolPair5Subs 0 3) mask
        + subspaceRank5 2 (boolPair5Subs 0 4) mask)

def ret5DecompW2 (mask : Nat) : Nat :=
  48 * subspaceRank5 2 (boolSing5Subs 0) mask
  + 20 * (subspaceRank5 2 (boolPair5Subs 0 1) mask
        + subspaceRank5 2 (boolPair5Subs 0 2) mask
        + subspaceRank5 2 (boolPair5Subs 0 3) mask
        + subspaceRank5 2 (boolPair5Subs 0 4) mask)
  + 32 * (subspaceRank5 2 (boolSing5Subs 1) mask
        + subspaceRank5 2 (boolSing5Subs 2) mask
        + subspaceRank5 2 (boolSing5Subs 3) mask
        + subspaceRank5 2 (boolSing5Subs 4) mask)

def ret5DecompW12 (mask : Nat) : Nat :=
  4 * subspaceRank5 2 gadgetG2Subs mask
  + 4 * subspaceRank5 2 gadgetG1Subs mask
  + 20 * (subspaceRank5 2 (boolPair5Subs 0 2) mask
        + subspaceRank5 2 (boolPair5Subs 0 3) mask
        + subspaceRank5 2 (boolPair5Subs 0 4) mask)
  + 12 * (subspaceRank5 2 (boolPair5Subs 1 2) mask
        + subspaceRank5 2 (boolPair5Subs 1 3) mask
        + subspaceRank5 2 (boolPair5Subs 1 4) mask)
  + 32 * subspaceRank5 2 (boolSing5Subs 0) mask
  + 48 * subspaceRank5 2 (boolSing5Subs 1) mask

/-- Kernel-certified check of ALL `C(6,5) = 6` five-object retrieval marginals of `h_uncond`! -/
def checkAll6RetMarg5 : Bool :=
  let okW1 := allBelow 31 fun k =>
    hUncondMarg5 (retObjMask 0) (retObjMask 2) (retObjMask 3) (retObjMask 4) (retObjMask 5) (k + 1)
    == ret5DecompW1 (k + 1)
  let okW2 := allBelow 31 fun k =>
    hUncondMarg5 (retObjMask 1) (retObjMask 2) (retObjMask 3) (retObjMask 4) (retObjMask 5) (k + 1)
    == ret5DecompW2 (k + 1)
  let triples := [(2,3,4), (2,3,5), (2,4,5), (3,4,5)]
  let okW12 := triples.all fun (a, b, c) =>
    allBelow 31 fun k =>
      hUncondMarg5 (retObjMask 0) (retObjMask 1) (retObjMask a) (retObjMask b) (retObjMask c) (k + 1)
      == ret5DecompW12 (k + 1)
  okW1 && okW2 && okW12

theorem checkAll6RetMarg5_ok : checkAll6RetMarg5 = true := by decide

/-! ### Exact Single `F_2^64` Linear-Subspace Realization of ALL 6 Retrieval Objects (`T1j`) -/

/-- Exact 6-variable marginal of `h_uncond` on `{W1, W2, A1, A2, A3, A4}` (`mask ∈ 1..63`). -/
def hUncondRet6 (mask : Nat) : Nat :=
  let u0 := if (mask &&& 1) != 0 then retObjMask 0 else 0
  let u1 := if (mask &&& 2) != 0 then retObjMask 1 else 0
  let u2 := if (mask &&& 4) != 0 then retObjMask 2 else 0
  let u3 := if (mask &&& 8) != 0 then retObjMask 3 else 0
  let u4 := if (mask &&& 16) != 0 then retObjMask 4 else 0
  let u5 := if (mask &&& 32) != 0 then retObjMask 5 else 0
  hUncond (u0 ||| u1 ||| u2 ||| u3 ||| u4 ||| u5)

/-- Evaluate a 6-variable integer linear functional `c` (on masks 1..63) on a rank function `r`. -/
def evalFunc6 (c : Nat → Int) (r : Nat → Nat) : Int :=
  evalFuncGo c r 63

/-- Toggle bit `b` in a strictly increasing `List Nat` (exact `F_2` addition of `e_b`, pure structural recursion). -/
def toggleBit (b : Nat) : List Nat → List Nat
  | [] => [b]
  | x :: xs =>
    if b < x then b :: x :: xs
    else if b == x then xs
    else x :: toggleBit b xs

/-- Normalize any list of coordinate indices `< d` into a canonical strictly increasing `F_2^d` support. -/
def toSparseF2Go (d : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc => toSparseF2Go d bs (if b < d then toggleBit b acc else acc)

def toSparseF2 (d : Nat) (bits : List Nat) : List Nat :=
  toSparseF2Go d bits []

/-- Exact `F_2` vector XOR on strictly increasing `List Nat` supports (100% structural recursion!). -/
def xorSparse (a : List Nat) : List Nat → List Nat
  | [] => a
  | x :: xs => xorSparse (toggleBit x a) xs

/-- Transparent bucket lookup (zero external `List.lookup` module opacity!). -/
def bucketLookup (key : Nat) : List (Nat × List Nat) → Option (List Nat)
  | [] => none
  | (k, row) :: rest => if k == key then some row else bucketLookup key rest

/-- 6-level binary radix trie (`0..63` in exact depth 6, bucketed mod 64 for arbitrary `d : Nat`). -/
inductive PivotTrie where
  | empty
  | leaf (bucket : List (Nat × List Nat))
  | node (l r : PivotTrie)

def trieLookup : Nat → Nat → Nat → PivotTrie → Option (List Nat)
  | _, _, _, PivotTrie.empty => none
  | _, key, _, PivotTrie.leaf b => bucketLookup key b
  | 0, _, _, PivotTrie.node _ _ => none
  | d + 1, key, bits, PivotTrie.node l r =>
    if bits % 2 == 0 then trieLookup d key (bits / 2) l else trieLookup d key (bits / 2) r

def trieInsert : Nat → Nat → Nat → List Nat → PivotTrie → PivotTrie
  | 0, key, _, row, PivotTrie.empty => PivotTrie.leaf [(key, row)]
  | 0, key, _, row, PivotTrie.leaf b => PivotTrie.leaf ((key, row) :: b)
  | 0, _, _, _, PivotTrie.node l r => PivotTrie.node l r
  | d + 1, key, bits, row, PivotTrie.empty =>
    if bits % 2 == 0 then
      PivotTrie.node (trieInsert d key (bits / 2) row PivotTrie.empty) PivotTrie.empty
    else
      PivotTrie.node PivotTrie.empty (trieInsert d key (bits / 2) row PivotTrie.empty)
  | _ + 1, key, _, row, PivotTrie.leaf b => PivotTrie.leaf ((key, row) :: b)
  | d + 1, key, bits, row, PivotTrie.node l r =>
    if bits % 2 == 0 then
      PivotTrie.node (trieInsert d key (bits / 2) row l) r
    else
      PivotTrie.node l (trieInsert d key (bits / 2) row r)

def reduceSparse : Nat → PivotTrie → List Nat → List Nat
  | 0, _, v => v
  | _, _, [] => []
  | fuel + 1, t, p :: rest =>
    Option.casesOn (motive := fun _ => List Nat) (trieLookup 6 p p t)
      (p :: rest)
      (fun brow => reduceSparse fuel t (xorSparse (p :: rest) brow))

def gf2RankSparseGo (d : Nat) : List (List Nat) → PivotTrie → Nat → Nat
  | [], _, rk => rk
  | row :: rest, t, rk =>
    let v := toSparseF2 d row
    match reduceSparse d t v with
    | [] => gf2RankSparseGo d rest t rk
    | p :: pt => gf2RankSparseGo d rest (trieInsert 6 p p (p :: pt) t) (rk + 1)

/-- Exact `F_2^d` Gaussian elimination rank on sparse coordinate-support rows (100% structural recursion,
    zero `Nat.bitwise`, zero `WellFounded.fix`, blazingly fast across ALL 6 proof kernels!). -/
def gf2RankSparse (d : Nat) (rows : List (List Nat)) : Nat :=
  gf2RankSparseGo d rows PivotTrie.empty 0

/-- Transparent list indexing helper (zero `List.getD` / `List.range` module opacity). -/
def getSub6 : List (List (List Nat)) → Nat → List (List Nat)
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getSub6 xs n

/-- Exact 6-subspace rank over `F_2^d` for any `mask ∈ 1..63` (each row given by its set-bit indices). -/
def subspaceRank6F2 (d : Nat) (subs : List (List (List Nat))) (mask : Nat) : Nat :=
  let s0 := if (mask % 2) == 1 then getSub6 subs 0 else []
  let s1 := if ((mask / 2) % 2) == 1 then getSub6 subs 1 else []
  let s2 := if ((mask / 4) % 2) == 1 then getSub6 subs 2 else []
  let s3 := if ((mask / 8) % 2) == 1 then getSub6 subs 3 else []
  let s4 := if ((mask / 16) % 2) == 1 then getSub6 subs 4 else []
  let s5 := if ((mask / 32) % 2) == 1 then getSub6 subs 5 else []
  gf2RankSparse d (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5)

/-- Helper building `[base, base+1, ..., base+len-1]` as singleton unit-vector rows `[b]` (100% transparent). -/
def unitRows (base n : Nat) : List (List Nat) :=
  Nat.rec (motive := fun _ => Nat → List (List Nat)) (fun _ => []) (fun _ ih b => [b] :: ih (b + 1)) n base

/-- The 3 sparse 3-bit `Z_4`-cyclic generator rows in `F_2^20` (total weight 9!):
    `[8, 17, 19]`, `[11, 12, 18]`, `[5, 11, 18]` rotated by `+5i mod 20` for server `i ∈ {0..3}`. -/
def ret6CyclicBaseBits : List (List Nat) :=
  [[8, 17, 19], [11, 12, 18], [5, 11, 18]]

/-- Server `i`'s 3 paired interference vectors shifted into `W_2` coordinates `32..51` of `F_2^64`. -/
def ret6ServerPairedRows (i : Nat) : List (List Nat) :=
  [ [20 + 3 * i + 0, 32 + (8 + 5 * i) % 20, 32 + (17 + 5 * i) % 20, 32 + (19 + 5 * i) % 20],
    [20 + 3 * i + 1, 32 + (11 + 5 * i) % 20, 32 + (12 + 5 * i) % 20, 32 + (18 + 5 * i) % 20],
    [20 + 3 * i + 2, 32 + (5 + 5 * i) % 20, 32 + (11 + 5 * i) % 20, 32 + (18 + 5 * i) % 20] ]

/-- Server `i`'s 13-dimensional subspace `A_i ⊂ F_2^64`:
    5 pure `W_1` basis vectors (`P_i`), 5 pure `W_2` basis vectors (`Q_i`), and 3 paired vectors. -/
def ret6ServerSub (i : Nat) : List (List Nat) :=
  unitRows (5 * i) 5 ++ unitRows (32 + 5 * i) 5 ++ ret6ServerPairedRows i

/-- The SINGLE explicit `F_2^64` 6-subspace arrangement `(W1, W2, A0, A1, A2, A3)` realizing
    ALL 64 subset entropies of `h_uncond` on `{W1, W2, A1, A2, A3, A4}` at exact scale factor 4! -/
def ret6F2Arrangement : List (List (List Nat)) :=
  [ unitRows 0 32,
    unitRows 32 32,
    ret6ServerSub 0,
    ret6ServerSub 1,
    ret6ServerSub 2,
    ret6ServerSub 3 ]

/-- Slice helper checking `hUncondRet6 m == 4 * subspaceRank6F2 64 ret6F2Arrangement m` on `[lo, hi)`. -/
def checkRet6F2Slice (lo hi : Nat) : Bool :=
  allBelow (hi - lo) fun t =>
    let m := lo + t
    hUncondRet6 m == 4 * subspaceRank6F2 64 ret6F2Arrangement m

private theorem allBelow_ok (n : Nat) (p : Nat → Bool) (h : allBelow n p = true) :
    ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro _ hk; omega
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro k hk
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with
    | inl heq => subst heq; exact h.2
    | inr hlt => exact ih h.1 k hlt

/-- Balanced sliced kernel verification of ALL 63 non-empty subsets of `(W1, W2, A0, A1, A2, A3)`
    directly in `F_2^64` (`0` mismatches, zero `native_decide`, blazingly fast across all 6 kernels!). -/
theorem checkRet6F2Slice_1_16 : checkRet6F2Slice 1 16 = true := by decide
theorem checkRet6F2Slice_16_32 : checkRet6F2Slice 16 32 = true := by decide
theorem checkRet6F2Slice_32_48 : checkRet6F2Slice 32 48 = true := by decide
theorem checkRet6F2Slice_48_64 : checkRet6F2Slice 48 64 = true := by decide

/-- Exact `F_2^64` realization theorem for EVERY mask `1 ≤ m ≤ 63`:
    `hUncondRet6 m = 4 * subspaceRank6F2 64 ret6F2Arrangement m`. -/
theorem h_uncond_ret6_eq_4_times_f2_64 :
    ∀ m : Nat, 1 ≤ m → m ≤ 63 →
      hUncondRet6 m = 4 * subspaceRank6F2 64 ret6F2Arrangement m := by
  intro m hm1 hm63
  by_cases h1 : m < 16
  · have h := allBelow_ok 15 _ checkRet6F2Slice_1_16 (m - 1) (by omega)
    have hidx : 1 + (m - 1) = m := by omega
    rw [hidx] at h; exact beq_iff_eq.mp h
  · by_cases h2 : m < 32
    · have h := allBelow_ok 16 _ checkRet6F2Slice_16_32 (m - 16) (by omega)
      have hidx : 16 + (m - 16) = m := by omega
      rw [hidx] at h; exact beq_iff_eq.mp h
    · by_cases h3 : m < 48
      · have h := allBelow_ok 16 _ checkRet6F2Slice_32_48 (m - 32) (by omega)
        have hidx : 32 + (m - 32) = m := by omega
        rw [hidx] at h; exact beq_iff_eq.mp h
      · have h := allBelow_ok 16 _ checkRet6F2Slice_48_64 (m - 48) (by omega)
        have hidx : 48 + (m - 48) = m := by omega
        rw [hidx] at h; exact beq_iff_eq.mp h

end
end TriadFrontier.PIRLinearCerts
