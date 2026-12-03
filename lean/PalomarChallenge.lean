module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander S. Donahue
-- Standalone zero-import Palomar Challenge Contract for coded-pir-mlwe-complexity-lab.
namespace TriadFrontier.AlgebraCore
@[expose] public section
class CommRing (R : Type) extends Add R, Sub R, Mul R, Neg R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + (-a) = 0
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
class SimpleField (F : Type) extends CommRing F where
  inv : F → F
  zero_ne_one : (0 : F) ≠ (1 : F)
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1
def rPow {R : Type} [CommRing R] (a : R) : Nat → R
  | 0 => 1
  | k + 1 => rPow a k * a
def sumR {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | k + 1, f => sumR k f + f k
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumInt k f + f k
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)
def f2Inv (a : Fin 2) : Fin 2 := a
instance instSimpleFieldFin2 : SimpleField (Fin 2) where
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + 2 - b.val) % 2, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg a := a
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  inv := f2Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  sub_eq := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
def f3Inv (a : Fin 3) : Fin 3 := a
instance instSimpleFieldFin3 : SimpleField (Fin 3) where
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + 3 - b.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  inv := f3Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  sub_eq := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
end
end TriadFrontier.AlgebraCore
namespace TriadFrontier.KoszulTensor
open TriadFrontier.AlgebraCore
@[expose] public section
def natToR {R : Type} [CommRing R] (n : Nat) : R := Nat.rec (0 : R) (fun _ ih => ih + 1) n
def intToR {R : Type} [CommRing R] : Int → R
  | Int.ofNat n => natToR n
  | Int.negSucc n => -(natToR (n + 1))
def matMulF {R : Type} [CommRing R] (k : Nat) (A B : Nat → Nat → R) (i j : Nat) : R := sumR k (fun t => A i t * B t j)
def matIdF {R : Type} [CommRing R] (i j : Nat) : R := if i = j then 1 else 0
def HasTensorRankAtMost {F : Type} [SimpleField F] (n bDim cDim r : Nat) (T : Nat → Nat → Nat → F) : Prop := ∃ (U V W : Nat → Nat → F), ∀ a b c, a < n → b < bDim → c < cDim → T a b c = sumR r (fun s => U s a * V s b * W s c)
def matMul2Tensor (a b c : Nat) : Int := if a / 2 = c / 2 && a % 2 = b / 2 && b % 2 = c % 2 && a < 4 && b < 4 && c < 4 then 1 else 0
def tensor3Bin (a b c : Nat) : Int :=
  match a, b, c with
  | 0, 1, 2 => 1
  | 0, 2, 1 => 1
  | 0, 2, 2 => 1
  | 1, 0, 2 => 1
  | 1, 1, 0 => 1
  | 2, 0, 1 => 1
  | 2, 2, 0 => 1
  | _, _, _ => 0
def matMulTensor (m a b c : Nat) : Int := let n := m * m; if a / m = c / m && a % m = b / m && b % m = c % m && a < n && b < n && c < n then 1 else 0
end
end TriadFrontier.KoszulTensor
namespace TriadFrontier.BrockettDobkin
open TriadFrontier.AlgebraCore
open TriadFrontier.KoszulTensor
@[expose] public section
def rectMatMulTensor (m k p a b c : Nat) : Int :=
  let i := a / k; let j := a % k
  let j' := b / p; let l := b % p
  let i' := c / p; let l' := c % p
  if i < m ∧ j < k ∧ j' < k ∧ l < p ∧ i' < m ∧ l' < p ∧ i = i' ∧ j = j' ∧ l = l'
  then 1 else 0
end
end TriadFrontier.BrockettDobkin
namespace TriadFrontier.PIRCertificates
@[expose] public section
def allBelow (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun k ih => ih && p k) n
def sumMod11 (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun k ih => (ih + f k) % 11) n
def f11VRow (idx : Nat) : Nat := let _q := idx / 10; ((if _q < 1 then 0x26001930100603010062001420100302010037001110100a010100aa001 else 0x360100406010048001350100705010078001540100204010) / 2 ^ (24 * (idx % 10))) % 16777216
def f11V (k r c : Nat) : Nat := (f11VRow (k * 3 + r) >>> (4 * c)) &&& 15
def f11URow (idx : Nat) : Nat := let _q := idx / 13; ((if _q < 1 then 0x182000010400000b100000620000050800002100000244000008800001 else 0x6100000c2000006880000510) / 2 ^ (19 * (idx % 13))) % 524288
def f11U (k r c : Nat) : Nat := (f11URow (k * 3 + r) >>> (4 * c)) &&& 15
def f11ASelRow (idx : Nat) : Nat := (0x69452aa111377856a3603996a82113a23aa4 / 2 ^ (12 * idx)) % 4096
def f11ASel (k r c : Nat) : Nat := (f11ASelRow (k * 2 + r) >>> (4 * c)) &&& 15
def f11BSelRow (idx : Nat) : Nat := (0x2469702ca6ef428d91a07f345c90278a / 2 ^ (11 * idx)) % 2048
def f11BSel (k r c : Nat) : Nat := (f11BSelRow (k * 2 + r) >>> (4 * c)) &&& 15
def f11DesInvRow (idx : Nat) : Nat := let _q := idx / 5; ((if _q < 18 then (if _q < 9 then (if _q < 4 then (if _q < 2 then (if _q < 1 then 0x1393762a55225418a2214774a004005004007a0140a5044067a3149a5444 else 0x7a0190a70470a8214521699977a059137377410284634aa3290560650920) else (if _q < 3 then 0x800800600100780280160110278628216111200500600900820450160990 else 0x578a62458344430144424223050030070070435993a37a779435999a3aa7)) else (if _q < 6 then (if _q < 5 then 0x361762421888600800400400860280840440780220180140786628584444 else 0x220220880aa06120623582aa85a454798330100200100800610620210880) else (if _q < 7 then 0xa905906301106106702308005a94591631112616a70633005a08a4374663 else (if _q < 8 then 0x3574169a9660300900400700430390840770943139584777900900300100 else 0x351139842aaa99459544240051339a423aa6aa022099011006a982679711)))) else (if _q < 13 then (if _q < 11 then (if _q < 10 then 0x120410580110612541a58111100900200a00510390420aa0640a50120500 else 0x5a2672167aa06302108406300737411843334817a2370888200100800100) else (if _q < 12 then 0x800a007008004807a03708803a019040033024867a63788865a039300233 else 0x43655149a9553675129a1551500100300300850510630330485351163333)) else (if _q < 15 then (if _q < 14 then 0x540a901a06a048586a42166672441949a7aa5a81924281147603108a0450 else 0x400500600800940950760880194395a76888500a001006008506a0210660) else (if _q < 16 then 0x46aa13a9396651141762a774840840580160294554528a66861268318995 else (if _q < 17 then 0x1244138a79997007003005002706709305505a0530a30260a27267593555 else 0x140620590a70224082659377971392620448400300700900240130a70990))))) else (if _q < 27 then (if _q < 22 then (if _q < 20 then (if _q < 19 then 0x9703906204404a0290900730a9713976244445a9394005331214118a2997 else 0x5007001009a005003005005a035093055085a435593555700900200400) else (if _q < 21 then 0x973194931333836794a8a8224832798a8882a806707a0a80548827a8aa88 else 0xa908602602205a97868262223004001003007309403103300600400a0020)) else (if _q < 24 then (if _q < 23 then 0x2445181353355104301901907616436393995a1780822228900600600200 else 0xa008002002005a07808202201a030099093085a278a82222a5a500639133) else (if _q < 25 then 0x2199269452426a7136280219700400200a002705406209a0a2795476279a else (if _q < 26 then 0x140850300a206a2395a76379594a95900942008001008005590760450620 else 0xa009006009005a039076079085a139a76379200500600900a20950760790)))) else (if _q < 31 then (if _q < 29 then (if _q < 28 then 0x4612002a73631227a2450a579501306706706856138a723797a820314218 else 0x973786931842600800400400360a80140840410900a70a307367a8314584) else (if _q < 30 then 0x6a0a2019051065a0a295972173a350764588300600100200730860310420 else 0x6101906209a081060057033036151976279a0615007a7a63979785935843)) else (if _q < 33 then (if _q < 32 then 0x120a27546639600500700500360350670a507364352679a5100900200a00 else 0xa97a274139a55007947953423628604127972402404803603241949a8916) else (if _q < 34 then 0x6104307a059036194367a459700700300500970270130a50900940750820 else (if _q < 35 then 0x1263562645968909602503200a928679526297251a7a7143100300a00900 else 0x200500600900120350260590490a101407806124358264594a9051a54828)))))) / 2 ^ (48 * (idx % 5))) % 281474976710656
def f11DesInv (k r c : Nat) : Nat := (f11DesInvRow (k * 12 + r) >>> (4 * c)) &&& 15
def f11IntInvRow (idx : Nat) : Nat := let _q := idx / 8; ((if _q < 7 then (if _q < 3 then (if _q < 1 then 0xaa90148944020796359a90290464188607540865574268115325a20631381113 else (if _q < 2 then 0x6415085796a442a360022a10426738a97951984253061a671196343929583092 else 0xa6235a184961654a30763116034322850875a3665a5338305757682638355801)) else (if _q < 5 then (if _q < 4 then 0x2979335816436744760a8a7977957075862275998a088a216687137215240822 else 0x179a55422927a8110839862a18aa97467642a207065a871a4a1599661922298a) else (if _q < 6 then 0x2392773747a53999512374454125452153476928434153403277729561711219 else 0x159263988553337042319241409806006199a2a6563a92a494a7662576065963))) else (if _q < 11 then (if _q < 9 then (if _q < 8 then 0x4a61763958a7600248a61286a213911a16a14822045958175002622155980730 else 0x6680051001492a294a38a5929761469349931999362a32256422254131214713) else (if _q < 10 then 0x46564216838478337966a036207556052a22aa42797aa9995692365005948234 else 0x5799662071779688915a4408409806005360186a773899102374823a4896a313)) else (if _q < 13 then (if _q < 12 then 0x2a88154353aa292a6985aa062193411375478464352a609a07511a5a30071462 else 0x724a589534577a07172a5504046379903645888989a891814a99891588100834) else (if _q < 14 then 0x52386322a17951417549360264994289655a738823434a13869a8260564183a5 else 0x47a012928195a69236861660040980682a7568302834475874830a99a889068)))) / 2 ^ (32 * (idx % 8))) % 4294967296
def f11IntInv (k r c : Nat) : Nat := (f11IntInvRow (k * 8 + r) >>> (4 * c)) &&& 15
def f11IntPivPack (_ : Nat) : Nat := 2825138704
def f11IntPiv (k j : Nat) : Nat := (f11IntPivPack k >>> (4 * j)) &&& 15
def f11FlagVInvRow (idx : Nat) : Nat := let _q := idx / 12; ((if _q < 6 then (if _q < 3 then (if _q < 1 then 0x962540243860024317865005a29194299581004886980a00366046072499 else (if _q < 2 then 0x2696720048a91823766830012817628006147931330034005a6757a70024 else 0x868a21005437a2a9007a22353a83a0a006747a7320054751483702a90036)) else (if _q < 4 then 0x5009538a2a327524009532652300a87238136874600824a83aa0013651a4 else (if _q < 5 then 0x1436284132a35a7649577475237a89307509413281460677293004158272 else 0x177a3226012983a69a6a2a475305354888466403935a7a960a8024503767))) else (if _q < 9 then (if _q < 7 then 0x274925361079347354a886a776a56345144526583552a972799a82522a21 else (if _q < 8 then 0x86220272396a1562917a366834315a196091932396406872523537694850 else 0x34a64a699a579280245561871197665034a63216274929429a0291a1aa16)) else (if _q < 11 then (if _q < 10 then 0x5917216221387537a33761971198433152a969a229753aa956a968963116 else 0x1872423737171468138204a7530839985185051781a36403527664843051) else (if _q < 12 then 0xa41a8856a24774146908172024668591505a549781a6069856522a90461a else 0x4663a19410233766a29897317435)))) / 2 ^ (20 * (idx % 12))) % 1048576
def f11FlagVInv (k r c : Nat) : Nat := (f11FlagVInvRow (k * 5 + r) >>> (4 * c)) &&& 15
def f11FlagVPivPack (_ : Nat) : Nat := 274960
def f11FlagVPiv (k j : Nat) : Nat := (f11FlagVPivPack k >>> (4 * j)) &&& 15
def f11FlagUInvRow (idx : Nat) : Nat := let _q := idx / 12; ((if _q < 6 then (if _q < 3 then (if _q < 1 then 0x784200100601805089006842059a50010010250a0710015840a16300100 else (if _q < 2 then 0x2025009163025840010030640803200342108216001004089070180049a5 else 0x100109a69063401a8a0939300100a0215209a60a13102a8a0010090710)) else (if _q < 4 then 0x3828057a7001004037230791047a7039590010060a53a042a065450a262 else (if _q < 5 then 0xa02063070a0a162039a7001005010370a08056310758a001003058750372 else 0xa2140010060a08405040658a0484500100109058080201a590842800100))) else (if _q < 9 then (if _q < 7 then 0x2063a057050280100100709a4502170710705a040010040309a040104793 else (if _q < 8 then 0x1001063a70375018010740600100a0581407980a30a042030010050846 else 0x77a70982800100803604085008828043930010060375904230640609908)) else (if _q < 11 then (if _q < 10 then 0xa0120507300aa8a0541400100506108048005545087a7001007048090360 else 0x71500010020399a0822024900a7200010010a9060610011310654500100) else (if _q < 12 then 0x3039905a60034900010070544207aa07340022a000100801337095508530 else 0xa0411602660a91006a600010050266)))) / 2 ^ (20 * (idx % 12))) % 1048576
def f11FlagUInv (k r c : Nat) : Nat := (f11FlagUInvRow (k * 5 + r) >>> (4 * c)) &&& 15
def f11FlagUPivPack (_ : Nat) : Nat := 274960
def f11FlagUPiv (k j : Nat) : Nat := (f11FlagUPivPack k >>> (4 * j)) &&& 15
def f11SubPack (idx : Nat) : Nat := (0x150caa18d421a6430c86a185420a6410c82a085310862148421083210 / 2 ^ (15 * idx)) % 32768
def f11Sub (idx s : Nat) : Nat := (f11SubPack idx >>> (4 * s)) &&& 15
def f11PairPack (idx : Nat) : Nat := (0x22b54a542d46890a04a70d193074a132240a8c162840d080c1010 / 2 ^ (7 * idx)) % 128
def f11PairI (idx : Nat) : Nat := f11PairPack idx &&& 15
def f11PairJ (idx : Nat) : Nat := (f11PairPack idx >>> 4) &&& 15
def f11Alpha (srv : Nat) : Nat := srv + 1
def f11PV (n r c : Nat) : Nat := sumMod11 3 (fun t => f11ASel n r t * f11V n t c)
def f11PU (n r c : Nat) : Nat := sumMod11 3 (fun t => f11BSel n r t * f11U n t c)
def f11DesEntry (idx row col : Nat) : Nat := let srv := f11Sub idx (row / 3); let r := row % 3; if col < 6 then f11V srv r col else (f11V srv r (col - 6) * f11Alpha srv) % 11
def f11IntSubEntry (idx row j : Nat) : Nat := let srv := f11Sub idx (row / 2); let r := row % 2; let col := f11IntPiv idx j; if col < 6 then f11PU srv r col else (f11PU srv r (col - 6) * f11Alpha srv) % 11
def f11FlagVSubEntry (idx row j : Nat) : Nat := let col := f11FlagVPiv idx j; if row < 2 then f11PV (f11PairI idx) row col else f11V (f11PairJ idx) (row - 2) col
def f11FlagUSubEntry (idx row j : Nat) : Nat := let col := f11FlagUPiv idx j; if row < 2 then f11PU (f11PairI idx) row col else f11U (f11PairJ idx) (row - 2) col
def checkInvMod11 (n : Nat) (A B : Nat → Nat → Nat) : Bool := allBelow n fun i => allBelow n fun j => sumMod11 n (fun t => A i t * B t j) == (if i == j then 1 else 0)
def checkF11ByzantineRate25 : Bool := allBelow 15 (fun idx => checkInvMod11 12 (f11DesEntry idx) (f11DesInv idx)) && allBelow 15 (fun idx => checkInvMod11 8 (f11IntSubEntry idx) (f11IntInv idx)) && allBelow 30 (fun idx => checkInvMod11 5 (f11FlagVSubEntry idx) (f11FlagVInv idx)) && allBelow 30 (fun idx => checkInvMod11 5 (f11FlagUSubEntry idx) (f11FlagUInv idx))
def hUncondAt (r : Nat) : Nat := let _q := r / 28; ((if _q < 6 then (if _q < 3 then (if _q < 1 then 0x8040200c08030201006030180c04020180808030100c0602008080402008000 else (if _q < 2 then 0x3440201008038200e07038168a070281c0b43a28140741a4020100804020100 else 0x80381c0e06040180e07028140a050181a0f0682f13900783c1acc06928980a2)) else (if _q < 4 then 0x78401e0f06030180d078381a0b680401e0f0703c192c0602520100804020100 else (if _q < 5 then 0x7040200e05038141007028180c050181a0d0783c1a0d0683c1e0d06840200f0 else 0x8038200e07038180f080381c4c2803c200f0603c180e064a52010080401c100))) else (if _q < 9 then (if _q < 7 then 0x8038200e0803c200f0603c1810078301e0f080401e0f078401e0f06e4020100 else (if _q < 8 then 0x8040201006040181008030180c060202010080401c10070402010078401e100 else 0x80402010070381c0f0803c1e0d680402010070401c0e0702d20100804020100)) else (if _q < 10 then 0x803c200f080402010070401c10080381e0f080401e0f07840200f0784020100 else (if _q < 11 then 0x80402010080402010080402010080402010080401e100784020100804020100 else 0x20100804020100804020100804020100804020100804020100)))) / 2 ^ (9 * (r % 28))) % 512
def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat := let (a, b) := if a ≤ b then (a, b) else (b, a); let (c, d) := if c ≤ d then (c, d) else (d, c); let (a, c) := if a ≤ c then (a, c) else (c, a); let (b, d) := if b ≤ d then (b, d) else (d, b); let (b, c) := if b ≤ c then (b, c) else (c, b); (a, b, c, d)
def colexRank4 (a b c d : Nat) : Nat := let (s0, s1, s2, s3) := sort4 a b c d; let c2 := ((s1 + 1) * s1) / 2; let c3 := ((s2 + 2) * (s2 + 1) * s2) / 6; let c4 := ((s3 + 3) * (s3 + 2) * (s3 + 1) * s3) / 24; s0 + c2 + c3 + c4
def serverState (mask srv : Nat) : Nat := ((mask >>> srv) &&& 1) ||| (((mask >>> (4 + srv)) &&& 1) <<< 1) ||| (((mask >>> (8 + srv)) &&& 1) <<< 2)
def hUncond (mask : Nat) : Nat := hUncondAt (colexRank4 (serverState mask 0) (serverState mask 1) (serverState mask 2) (serverState mask 3))
def bitsFromStates (s0 s1 s2 s3 : Nat) : Nat :=
  let put (srv st : Nat) : Nat :=
    ((st &&& 1) <<< srv) ||| (((st >>> 1) &&& 1) <<< (4 + srv)) ||| (((st >>> 2) &&& 1) <<< (8 + srv))
  put 0 s0 ||| put 1 s1 ||| put 2 s2 ||| put 3 s3
def checkAllOrbitMonotone : Bool := allBelow 12 fun i => hUncond (4095 ^^^ (1 <<< i)) ≤ hUncond 4095
def checkSubmodAtMask (m : Nat) : Bool :=
  allBelow 12 fun i =>
    let bi := 1 <<< i
    if (m &&& bi) != 0 then true
    else
      allBelow i fun j =>
        let bj := 1 <<< j
        if (m &&& bj) != 0 then true
        else hUncond m + hUncond (m ||| bi ||| bj) ≤ hUncond (m ||| bi) + hUncond (m ||| bj)
def checkAll330OrbitsSubmod : Bool := allBelow 8 fun s3 => allBelow (s3 + 1) fun s2 => allBelow (s2 + 1) fun s1 => allBelow (s1 + 1) fun s0 => checkSubmodAtMask (bitsFromStates s0 s1 s2 s3)
def checkPIREqualities : Bool :=
  let eqBase :=
    hUncond 0 == 0 &&
    hUncond 1 == 64 && hUncond 3 == 128 && hUncond 15 == 128 &&
    hUncond 16 == 64 && hUncond 48 == 128 && hUncond 240 == 128 &&
    hUncond 255 == 256 &&
    hUncond (1 ||| 16 ||| 256) == hUncond (1 ||| 16) &&
    hUncond (15 ||| 3840) == hUncond 3840 &&
    hUncond 256 == 52 && hUncond 3840 == 208
  let checkPrivA (aMask : Nat) : Bool :=
    allBelow 16 fun sMask =>
      allBelow 16 fun tMask =>
        hUncond (sMask ||| (tMask <<< 4) ||| (aMask <<< 8)) ==
        hUncond (tMask ||| (sMask <<< 4) ||| (aMask <<< 8))
  eqBase && checkPrivA 0 && checkPrivA 1 && checkPrivA 3
def checkAll1485SingletonIngletons : Bool :=
  allBelow 12 fun b =>
    allBelow b fun a =>
      allBelow 12 fun d =>
        if d == a || d == b then true
        else
          allBelow d fun c =>
            if c == a || c == b then true
            else
              let A := 1 <<< a; let B := 1 <<< b; let C := 1 <<< c; let D := 1 <<< d
              hUncond A + hUncond B + hUncond (C ||| D) + hUncond (A ||| B ||| C) + hUncond (A ||| B ||| D) ≤
              hUncond (A ||| B) + hUncond (A ||| C) + hUncond (A ||| D) + hUncond (B ||| C) + hUncond (B ||| D)
end
end TriadFrontier.PIRCertificates
namespace TriadFrontier.PIRLinearCerts
open TriadFrontier.PIRCertificates
@[expose] public section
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
def subspaceRank4 (p : Nat) (subs : List (List (List Nat))) (mask : Nat) : Nat := let s0 := if (mask &&& 1) != 0 then subs.getD 0 [] else []; let s1 := if (mask &&& 2) != 0 then subs.getD 1 [] else []; let s2 := if (mask &&& 4) != 0 then subs.getD 2 [] else []; let s3 := if (mask &&& 8) != 0 then subs.getD 3 [] else []; matRankModP p (s0 ++ s1 ++ s2 ++ s3)
def subspaceRank5 (p : Nat) (subs : List (List (List Nat))) (mask : Nat) : Nat := let s0 := if (mask &&& 1) != 0 then subs.getD 0 [] else []; let s1 := if (mask &&& 2) != 0 then subs.getD 1 [] else []; let s2 := if (mask &&& 4) != 0 then subs.getD 2 [] else []; let s3 := if (mask &&& 8) != 0 then subs.getD 3 [] else []; let s4 := if (mask &&& 16) != 0 then subs.getD 4 [] else []; matRankModP p (s0 ++ s1 ++ s2 ++ s3 ++ s4)
def evalFuncGo (c : Nat → Int) (r : Nat → Nat) (n : Nat) : Int := Nat.rec (0 : Int) (fun k ih => ih + c (k + 1) * Int.ofNat (r (k + 1))) n
def evalFunc4 (c : Nat → Int) (r : Nat → Nat) : Int := evalFuncGo c r 15
def evalFunc5 (c : Nat → Int) (r : Nat → Nat) : Int := evalFuncGo c r 31
def linRay4Spec : List (Nat × List (List (List Nat))) := [ (2, [[], [], [], [[1]]]), (2, [[], [], [[1]], []]), (2, [[], [], [[1]], [[1]]]), (2, [[], [[1]], [], []]), (2, [[], [[1]], [], [[1]]]), (2, [[], [[1, 0]], [[0, 1]], [[1, 1]]]), (2, [[[1]], [], [], []]), (2, [[[1]], [], [], [[1]]]), (2, [[[1]], [], [[1]], []]), (2, [[[1, 0]], [], [[0, 1]], [[1, 1]]]), (2, [[[1]], [[1]], [], []]), (2, [[[1, 1]], [[1, 1]], [[1, 0]], [[0, 1]]]), (2, [[[1, 0]], [[0, 1]], [], [[1, 1]]]), (2, [[[1, 1]], [[1, 0]], [[1, 1]], [[0, 1]]]), (2, [[[1, 0]], [[0, 1]], [[1, 1]], []]), (3, [[[1, 0]], [[0, 1]], [[1, 1]], [[1, 2]]]), (2, [[[1, 0, 0]], [[0, 1, 0]], [[0, 0, 1]], [[1, 1, 1]]]), (2, [[[1, 0, 1]], [[0, 1, 1]], [[0, 0, 1]], [[1, 0, 0], [0, 1, 0]]]), (2, [[[1, 0, 1]], [[0, 1, 1]], [[1, 0, 0], [0, 1, 0]], [[0, 0, 1]]]), (2, [[[0, 1, 0]], [[1, 0, 0], [0, 0, 1]], [[0, 0, 1]], [[1, 0, 0], [0, 1, 0]]]), (2, [[[0, 1, 0]], [[1, 0, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0]], [[0, 0, 1]]]), (2, [[[1, 0, 0], [0, 1, 0]], [[0, 0, 1]], [[0, 1, 0]], [[1, 0, 0], [0, 0, 1]]]), (2, [[[1, 0, 0], [0, 1, 0]], [[0, 0, 1]], [[1, 0, 0], [0, 0, 1]], [[0, 1, 0]]]) ]
def linRay4At (r k : Nat) : Nat := let idx := r * 15 + k; let _q := idx / 128; ((if _q < 1 then 0x1551555544451111111aaa5a5515555414505050515555540550055015554000 else (if _q < 2 then 0x7fba7a65aaa9a996a652a65aaa9a596a6a6525aaa9a9555151515aa999945551 else 0x3ffa7bb6ffeee9dbffa7eb9fffae9e7ffa7fa5fffee99)) / 2 ^ (2 * (idx % 128))) % 4
def canonProf4At (c k : Nat) : Nat := let idx := c * 15 + k; let _q := idx / 28; ((if _q < 6 then (if _q < 3 then (if _q < 1 then 0x4a1d12874301013868340d0d0341a341389c34270d0681a270d0681a1a06834 else (if _q < 2 then 0x511d0e8404e1a0d034340d068c251250e8943a180809c341a068681a0d16ca2 else 0x502013868340d0d0341a34144a23a288e87420270d0681a1a068345e2894474)) else (if _q < 4 then 0x4a1d0c040340d068e06030140c050281009c341a068681a0d1a0c06028180a0 else (if _q < 5 then 0x30100d0341a30140a040250c07420250e860201a068345a2d100804a1d0c040 else 0x340d068c95a28100a23a1d080943a18080681a0d180a05020144743a1012874))) else (if _q < 9 then (if _q < 7 then 0x1a34968b440288e87420288e874201a06834602814080511d0e840511d0e840 else (if _q < 8 then 0x8040200c05028100c05028100681a0d1acb45a20144743a10144743a100d034 else 0x40281007420281007420180803460301408050200e84040200c040301006900)) else (if _q < 11 then (if _q < 10 then 0x401d080a0401d08060200d180c05020140803a10140803a100c0401a28100a0 else 0x202810074201d0803450201408050200e84050200e8403a10068e0602d100a0) else (if _q < 12 then 0x4020080802010100804020100804010100804010100402038180b4402d10074 else 0x8030180806020100406020100404010080c06030100c0402008080)))) / 2 ^ (9 * (idx % 28))) % 512
def perm4At (pi j : Nat) : Nat := let idx := pi * 4 + j; (0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4 / 2 ^ (2 * idx)) % 4
def permMask4 (pi m : Nat) : Nat := let b0 := if (m &&& 1) != 0 then (1 <<< perm4At pi 0) else 0; let b1 := if (m &&& 2) != 0 then (1 <<< perm4At pi 1) else 0; let b2 := if (m &&& 4) != 0 then (1 <<< perm4At pi 2) else 0; let b3 := if (m &&& 8) != 0 then (1 <<< perm4At pi 3) else 0; b0 ||| b1 ||| b2 ||| b3
def checkLinRay4Exact : Bool :=
  allBelow 23 fun r =>
    let spec := linRay4Spec.getD r (2, [])
    allBelow 15 fun k =>
      subspaceRank4 spec.1 spec.2 (k + 1) == linRay4At r k
def canonDecomp4 : List (List (Nat × Nat)) := [ [(0, 156), (1, 156), (3, 156), (6, 156)], [(0, 78), (1, 102), (3, 102), (5, 18), (6, 60), (7, 60), (16, 36)], [(0, 114), (1, 138), (3, 138), (5, 18), (6, 96), (7, 60)], [(0, 96), (1, 78), (3, 78), (6, 78), (16, 60), (17, 18)], [(0, 156), (1, 138), (3, 138), (6, 138), (17, 18)], [(0, 156), (1, 48), (2, 60), (3, 48), (4, 60), (6, 48), (7, 60), (16, 48)], [(0, 204), (1, 96), (2, 60), (3, 96), (4, 60), (6, 96), (7, 60)], [(0, 96), (1, 96), (3, 156), (7, 60), (8, 60), (9, 36)], [(0, 132), (1, 132), (3, 96), (4, 60), (6, 96), (8, 60)], [(0, 132), (1, 90), (3, 96), (5, 42), (6, 96), (8, 42), (13, 18)], [(0, 159), (1, 117), (3, 123), (6, 63), (8, 60), (12, 18), (16, 15)], [(0, 90), (1, 90), (3, 96), (5, 24), (6, 96), (9, 24), (17, 18), (18, 18)], [(0, 144), (1, 144), (3, 90), (6, 90), (12, 18), (14, 18), (16, 30)], [(0, 156), (1, 156), (3, 102), (6, 102), (12, 18), (14, 18), (16, 18)], [(0, 192), (1, 192), (5, 36), (9, 36), (19, 20), (20, 20), (21, 20), (22, 20)], [(0, 192), (1, 96), (3, 96), (8, 60), (10, 60), (14, 36)], [(5, 132), (6, 96), (11, 60)], [(0, 96), (1, 96), (3, 96), (9, 60), (10, 60), (16, 36)], [(0, 192), (1, 192), (3, 132), (6, 96), (10, 60)], [(5, 132), (6, 96), (15, 60)], [(0, 192), (1, 132), (3, 132), (6, 96), (14, 60)], [(15, 192)], [(0, 192), (14, 192)], [(0, 192), (1, 192), (3, 192), (6, 192)] ]
def sumDecomp4 (terms : List (Nat × Nat)) (k : Nat) : Nat := terms.foldl (fun acc tw => acc + tw.2 * linRay4At tw.1 k) 0
def checkCanonDecomp4 : Bool :=
  allBelow 24 fun p =>
    let terms := canonDecomp4.getD p []
    allBelow 15 fun k =>
      3 * canonProf4At p k == sumDecomp4 terms k
def hUncondMarg4 (m0 m1 m2 m3 mask : Nat) : Nat := let u0 := if (mask &&& 1) != 0 then m0 else 0; let u1 := if (mask &&& 2) != 0 then m1 else 0; let u2 := if (mask &&& 4) != 0 then m2 else 0; let u3 := if (mask &&& 8) != 0 then m3 else 0; hUncond (u0 ||| u1 ||| u2 ||| u3)
def retObjMask (j : Nat) : Nat :=
  match j with
  | 0 => 15
  | 1 => 240
  | 2 => 256
  | 3 => 512
  | 4 => 1024
  | _ => 2048
def sing495Quad (idx : Nat) : Nat := let _q := idx / 16; ((if _q < 15 then (if _q < 7 then (if _q < 3 then (if _q < 1 then 0x13a013901380137013601350134012b012a0129012801270126012501240123 else (if _q < 2 then 0x1680167015b015a0159015801570156014b014a01490148014701460145013b else 0x2360235023401ab019b019a018b018a0189017b017a01790178016b016a0169)) else (if _q < 5 then (if _q < 4 then 0x259025802570256024b024a02490248024702460245023b023a023902380237 else 0x29b029a028b028a0289027b027a02790278026b026a026902680267025b025a) else (if _q < 6 then 0x3680367035b035a0359035803570356034b034a0349034803470346034502ab else 0x4580457045603ab039b039a038b038a0389037b037a03790378036b036a0369))) else (if _q < 11 then (if _q < 9 then (if _q < 8 then 0x49a048b048a0489047b047a04790478046b046a046904680467045b045a0459 else 0x59b059a058b058a0589057b057a05790578056b056a05690568056704ab049b) else (if _q < 10 then 0x79b079a078b078a078906ab069b069a068b068a0689067b067a0679067805ab else 0x124712461245123b123a12391238123712361235123409ab08ab089b089a07ab)) else (if _q < 13 then (if _q < 12 then 0x1278126b126a126912681267125b125a1259125812571256124b124a12491248 else 0x134b134a1349134813471346134512ab129b129a128b128a1289127b127a1279) else (if _q < 14 then 0x1389137b137a13791378136b136a136913681367135b135a1359135813571356 else 0x146b146a146914681467145b145a145914581457145613ab139b139a138b138a)))) else (if _q < 23 then (if _q < 19 then (if _q < 17 then (if _q < 16 then 0x1578156b156a15691568156714ab149b149a148b148a1489147b147a14791478 else 0x168b168a1689167b167a1679167815ab159b159a158b158a1589157b157a1579) else (if _q < 18 then 0x23472346234519ab18ab189b189a17ab179b179a178b178a178916ab169b169a else 0x2378236b236a236923682367235b235a2359235823572356234b234a23492348)) else (if _q < 21 then (if _q < 20 then 0x2467245b245a245924582457245623ab239b239a238b238a2389237b237a2379 else 0x2568256724ab249b249a248b248a2489247b247a24792478246b246a24692468) else (if _q < 22 then 0x267a2679267825ab259b259a258b258a2589257b257a25792578256b256a2569 else 0x28ab289b289a27ab279b279a278b278a278926ab269b269a268b268a2689267b))) else (if _q < 27 then (if _q < 25 then (if _q < 24 then 0x347b347a34793478346b346a346934683467345b345a345934583457345629ab else 0x3589357b357a35793578356b356a35693568356734ab349b349a348b348a3489) else (if _q < 26 then 0x378936ab369b369a368b368a3689367b367a3679367835ab359b359a358b358a else 0x45794578456b456a45694568456739ab38ab389b389a37ab379b379a378b378a)) else (if _q < 29 then (if _q < 28 then 0x469a468b468a4689467b467a4679467845ab459b459a458b458a4589457b457a else 0x567b567a5679567849ab48ab489b489a47ab479b479a478b478a478946ab469b) else (if _q < 30 then 0x59ab58ab589b589a57ab579b579a578b578a578956ab569b569a568b568a5689 else 0x89ab79ab78ab789b789a69ab68ab689b689a67ab679b679a678b678a6789))))) / 2 ^ (16 * (idx % 16))) % 65536
def sing495Cert (idx : Nat) : Nat := let _q := idx / 25; ((if _q < 10 then (if _q < 5 then (if _q < 2 then (if _q < 1 then 0x2287c9f27117b8a2288a1967699464a1084210841da6599464a1084210841f8 else 0x1928421084210460e93a4e83a0d06b9f2711c27c9ae711c28a1f27c97d70a28) else (if _q < 3 then 0x1ae711f2709f25f5f270a287c9c46b9c28a2287c9c47c97b8a2288a196651da else (if _q < 4 then 0x1c2711ae7c9c28a1c47c9ae70a288a1c47c9f25ee288a2283a5183bce8340e8 else 0xb8719f57d57a7d5c67d57a865f57d5c65ea19864ef3bd18340e83a17d7c9f2))) else (if _q < 7 then (if _q < 6 then 0x100719c47d5aa4c10140500400d0719f5711aa7d5c6711aa86548521482e0b8 else 0x2288a1966519276a108421084051084210850741d3034100401014c107400d0) else (if _q < 8 then 0xe8341183bcee6b9c4709f27c97d709f28a1f27117b7ca288a1f2711c26ba28 else (if _q < 9 then 0x1183b97d7c9c27c9c46b9c27ca28711f25edf28a228711f2709ae8a2288a0e9 else 0x1304010040501345c67d5aa711f5719aa712197d5f55edc4866193bcd03a0ef)))) else (if _q < 15 then (if _q < 12 then (if _q < 11 then 0x101400d04c107419c6711aa7d5482e0b8521482f9c67d57a7d5f57197a7d619 else 0x1f28a1c4709ae7ca288a1c4709f26ba288a2280845109c2741cd0401074c106) else (if _q < 13 then 0x1c47d57b7d5c4865f56a9c671219864d03bcee3bcee4617d709f27c9c45edf2 else (if _q < 14 then 0x1f5401013453041907719aa711f57d57b711f5865004c106404d1405c66a9f5 else 0x1aa7d5c6712198642709c510b4d041d0641d064c0b8520be520be521c65e9f5))) else (if _q < 17 then (if _q < 16 then 0x1075edf5711f56a9c6711f58650641930345014057b7d5f5711aa719f571219 else 0x2d0b42d144be2f9482f948520d141907419074c17b711f57d5063450141930) else (if _q < 18 then 0xe9460ef3a0d03a196651da649183a4e93a0e83419676994649da65994649f8 else (if _q < 19 then 0xd03a0ef460ee3a4e8341183bcee65994649da1a4390e4393bcef460d03a0e8 else 0x45114451a43f0fc69114d03bcee3bcee460391a43f0fcef))))) / 2 ^ (10 * (idx % 25))) % 1024
def ret15Quad (idx : Nat) : Nat := (0x23454d1524548d52340d1424508d4234051413504d01250490123 / 2 ^ (14 * idx)) % 16384
def ret15Cert (idx : Nat) : Nat := (0x132994ca65028140a06c160b0582c160 / 2 ^ (9 * idx)) % 512
def allBelowRangeGo : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _ => true
  | fuel + 1, lo, hi, p =>
    if hi ≤ lo then true
    else if lo + 1 == hi then p lo
    else
      let mid := (lo + hi) / 2
      allBelowRangeGo fuel lo mid p && allBelowRangeGo fuel mid hi p
def allBelowRange (lo hi : Nat) (p : Nat → Bool) : Bool := allBelowRangeGo 12 lo hi p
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
def checkAll510Marg4 : Bool := checkSingMarg4Slice 0 100 && checkSingMarg4Slice 100 200 && checkSingMarg4Slice 200 300 && checkSingMarg4Slice 300 400 && checkSingMarg4Slice 400 495 && checkRet15Marg4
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
def hUncondMarg5 (m0 m1 m2 m3 m4 mask : Nat) : Nat := let u0 := if (mask &&& 1) != 0 then m0 else 0; let u1 := if (mask &&& 2) != 0 then m1 else 0; let u2 := if (mask &&& 4) != 0 then m2 else 0; let u3 := if (mask &&& 8) != 0 then m3 else 0; let u4 := if (mask &&& 16) != 0 then m4 else 0; hUncond (u0 ||| u1 ||| u2 ||| u3 ||| u4)
def boolSing5Subs (i : Nat) : List (List (List Nat)) := (List.range 5).map (fun k => if k == i then [[1]] else [])
def boolPair5Subs (i j : Nat) : List (List (List Nat)) := (List.range 5).map (fun k => if k == i || k == j then [[1]] else [])
def coreW1Subs : List (List (List Nat)) := [[[0, 0, 1, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 0, 1]], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]], [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]]
def gadgetG1Subs : List (List (List Nat)) := [[[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0]], [[0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1]], [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 1]]]
def gadgetG2Subs : List (List (List Nat)) := [[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]], [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1]], [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0]]]
def ret5DecompW1 (mask : Nat) : Nat := 16 * subspaceRank5 2 coreW1Subs mask + 20 * (subspaceRank5 2 (boolPair5Subs 0 1) mask + subspaceRank5 2 (boolPair5Subs 0 2) mask + subspaceRank5 2 (boolPair5Subs 0 3) mask + subspaceRank5 2 (boolPair5Subs 0 4) mask)
def ret5DecompW2 (mask : Nat) : Nat := 48 * subspaceRank5 2 (boolSing5Subs 0) mask + 20 * (subspaceRank5 2 (boolPair5Subs 0 1) mask + subspaceRank5 2 (boolPair5Subs 0 2) mask + subspaceRank5 2 (boolPair5Subs 0 3) mask + subspaceRank5 2 (boolPair5Subs 0 4) mask) + 32 * (subspaceRank5 2 (boolSing5Subs 1) mask + subspaceRank5 2 (boolSing5Subs 2) mask + subspaceRank5 2 (boolSing5Subs 3) mask + subspaceRank5 2 (boolSing5Subs 4) mask)
def ret5DecompW12 (mask : Nat) : Nat := 4 * subspaceRank5 2 gadgetG2Subs mask + 4 * subspaceRank5 2 gadgetG1Subs mask + 20 * (subspaceRank5 2 (boolPair5Subs 0 2) mask + subspaceRank5 2 (boolPair5Subs 0 3) mask + subspaceRank5 2 (boolPair5Subs 0 4) mask) + 12 * (subspaceRank5 2 (boolPair5Subs 1 2) mask + subspaceRank5 2 (boolPair5Subs 1 3) mask + subspaceRank5 2 (boolPair5Subs 1 4) mask) + 32 * subspaceRank5 2 (boolSing5Subs 0) mask + 48 * subspaceRank5 2 (boolSing5Subs 1) mask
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
def hUncondRet6 (mask : Nat) : Nat := let u0 := if (mask &&& 1) != 0 then retObjMask 0 else 0; let u1 := if (mask &&& 2) != 0 then retObjMask 1 else 0; let u2 := if (mask &&& 4) != 0 then retObjMask 2 else 0; let u3 := if (mask &&& 8) != 0 then retObjMask 3 else 0; let u4 := if (mask &&& 16) != 0 then retObjMask 4 else 0; let u5 := if (mask &&& 32) != 0 then retObjMask 5 else 0; hUncond (u0 ||| u1 ||| u2 ||| u3 ||| u4 ||| u5)
def evalFunc6 (c : Nat → Int) (r : Nat → Nat) : Int := evalFuncGo c r 63
def toggleBit (b : Nat) : List Nat → List Nat
  | [] => [b]
  | x :: xs =>
    if b < x then b :: x :: xs
    else if b == x then xs
    else x :: toggleBit b xs
def toSparseF2Go (d : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc => toSparseF2Go d bs (if b < d then toggleBit b acc else acc)
def toSparseF2 (d : Nat) (bits : List Nat) : List Nat := toSparseF2Go d bits []
def xorSparse (a : List Nat) : List Nat → List Nat
  | [] => a
  | x :: xs => xorSparse (toggleBit x a) xs
def bucketLookup (key : Nat) : List (Nat × List Nat) → Option (List Nat)
  | [] => none
  | (k, row) :: rest => if k == key then some row else bucketLookup key rest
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
def gf2RankSparse (d : Nat) (rows : List (List Nat)) : Nat := gf2RankSparseGo d rows PivotTrie.empty 0
def getSub6 : List (List (List Nat)) → Nat → List (List Nat)
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getSub6 xs n
def subspaceRank6F2 (d : Nat) (subs : List (List (List Nat))) (mask : Nat) : Nat := let s0 := if (mask % 2) == 1 then getSub6 subs 0 else []; let s1 := if ((mask / 2) % 2) == 1 then getSub6 subs 1 else []; let s2 := if ((mask / 4) % 2) == 1 then getSub6 subs 2 else []; let s3 := if ((mask / 8) % 2) == 1 then getSub6 subs 3 else []; let s4 := if ((mask / 16) % 2) == 1 then getSub6 subs 4 else []; let s5 := if ((mask / 32) % 2) == 1 then getSub6 subs 5 else []; gf2RankSparse d (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5)
def unitRows (base n : Nat) : List (List Nat) := Nat.rec (motive := fun _ => Nat → List (List Nat)) (fun _ => []) (fun _ ih b => [b] :: ih (b + 1)) n base
def ret6ServerPairedRows (i : Nat) : List (List Nat) := [ [20 + 3 * i + 0, 32 + (8 + 5 * i) % 20, 32 + (17 + 5 * i) % 20, 32 + (19 + 5 * i) % 20], [20 + 3 * i + 1, 32 + (11 + 5 * i) % 20, 32 + (12 + 5 * i) % 20, 32 + (18 + 5 * i) % 20], [20 + 3 * i + 2, 32 + (5 + 5 * i) % 20, 32 + (11 + 5 * i) % 20, 32 + (18 + 5 * i) % 20] ]
def ret6ServerSub (i : Nat) : List (List Nat) := unitRows (5 * i) 5 ++ unitRows (32 + 5 * i) 5 ++ ret6ServerPairedRows i
def ret6F2Arrangement : List (List (List Nat)) := [ unitRows 0 32, unitRows 32 32, ret6ServerSub 0, ret6ServerSub 1, ret6ServerSub 2, ret6ServerSub 3 ]
end
end TriadFrontier.PIRLinearCerts
namespace TriadFrontier.PIRKoszul
open TriadFrontier.AlgebraCore
open TriadFrontier.PIRCertificates
open TriadFrontier.PIRLinearCerts
@[expose] public section
def momentVec {R : Type} [CommRing R] (α : R) (i : Nat) : R := rPow α i
def shiftedDiffVec {R : Type} [CommRing R] (α : R) (r i : Nat) : R := if i = r + 1 then 1 else if i = r then -α else 0
def dotR {R : Type} [CommRing R] (T : Nat) (u v : Nat → R) : R := sumR T (fun i => u i * v i)
def koszulLambda (T Tp K : Nat) : Nat := (K + T - Tp) * chooseNat (T - 1) (Tp - 1)
def koszulDen (E K T : Nat) : Int := (E : Int) * E + ((K : Int) + T - 2) * E - (K : Int) * T
def lfsrDen (E K T : Nat) : Int := (E : Int) + K + T - 1
abbrev Vec4 (F : Type) := Fin 4 → F
def Nonzero4 {F : Type} [SimpleField F] (v : Vec4 F) : Prop := ∃ i : Fin 4, v i ≠ 0
def InSpan2 {F : Type} [SimpleField F] (u v x : Vec4 F) : Prop := ∃ a b : F, ∀ i, x i = a * u i + b * v i
def InSpan3 {F : Type} [SimpleField F] (u v w x : Vec4 F) : Prop := ∃ a b c : F, ∀ i, x i = a * u i + b * v i + c * w i
def mutI (H : Nat → Int) (a b : Nat) : Int := H a + H b - H (a ||| b)
def condI (H : Nat → Int) (a b c : Nat) : Int := H (a ||| c) + H (b ||| c) - H c - H ((a ||| b) ||| c)
def ingletonQ (H : Nat → Int) (a b c d : Nat) : Int := condI H a b c + condI H a b d + mutI H c d - mutI H a b
def zhangYeungQ (H : Nat → Int) (a b c d : Nat) : Int := mutI H a b + mutI H a (c ||| d) + 3 * condI H c d a + condI H c d b - 2 * mutI H c d
def koszulMFileDen (M E K T : Nat) : Int := (E : Int) * ((E : Int) - 1) + ((M : Int) - 1) * (((K : Int) + T - 1) * E - (K : Int) * T)
def nonShannonConeQ (H : Nat → Int) (a b c d : Nat) (α c1 c2 c3 c4 c5 c6 : Nat) : Int := (α : Int) * ingletonQ H c d a b + (c1 : Int) * condI H a c d + (c2 : Int) * condI H a d c + (c3 : Int) * condI H c d a + (c4 : Int) * condI H b c d + (c5 : Int) * condI H b d c + (c6 : Int) * condI H c d b
def matusFamilyQ (H : Nat → Int) (a b c d : Nat) (s : Nat) : Int := (s : Int) * ingletonQ H c d a b + (1 : Int) * condI H a c d + (s : Int) * condI H a d c + (((s * (s + 1)) / 2 : Nat) : Int) * condI H c d a + (((s * (s - 1)) / 2 : Nat) : Int) * condI H b c d
end
end TriadFrontier.PIRKoszul
namespace TriadFrontier.LinearRankSoundness
open TriadFrontier.AlgebraCore
open TriadFrontier.KoszulTensor
open TriadFrontier.PIRLinearCerts
@[expose] public section
def linCombList {F : Type} [SimpleField F] : List (Nat → F) → (Nat → F) → Nat → F
  | [], _, _ => 0
  | r :: rs, cs, j => cs 0 * r j + linCombList rs (fun i => cs (i + 1)) j
def InSpan {F : Type} [SimpleField F] (d : Nat) (rows : List (Nat → F)) (v : Nat → F) : Prop := ∃ cs : Nat → F, ∀ j, j < d → v j = linCombList rows cs j
def LinIndep {F : Type} [SimpleField F] (d : Nat) (basis : List (Nat → F)) : Prop := ∀ cs : Nat → F, (∀ j, j < d → linCombList basis cs j = 0) → ∀ i, i < basis.length → cs i = 0
def HasSpanDim {F : Type} [SimpleField F] (d : Nat) (rows : List (Nat → F)) (k : Nat) : Prop := ∃ basis : List (Nat → F), basis.length = k ∧ LinIndep d basis ∧ (∀ b ∈ basis, InSpan d rows b) ∧ (∀ r ∈ rows, InSpan d basis r)
def sparseVec (d : Nat) : List Nat → Nat → Fin 2
  | [], _ => 0
  | b :: bs, j => (if b < d ∧ b = j then (1 : Fin 2) else 0) + sparseVec d bs j
def denseVec2 (row : List Nat) (j : Nat) : Fin 2 := ⟨row.getD j 0 % 2, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩
def denseVec3 (row : List Nat) (j : Nat) : Fin 3 := ⟨row.getD j 0 % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
def ret6SubsetRows (mask : Nat) : List (List Nat) := let s0 := if (mask % 2) == 1 then getSub6 ret6F2Arrangement 0 else []; let s1 := if ((mask / 2) % 2) == 1 then getSub6 ret6F2Arrangement 1 else []; let s2 := if ((mask / 4) % 2) == 1 then getSub6 ret6F2Arrangement 2 else []; let s3 := if ((mask / 8) % 2) == 1 then getSub6 ret6F2Arrangement 3 else []; let s4 := if ((mask / 16) % 2) == 1 then getSub6 ret6F2Arrangement 4 else []; let s5 := if ((mask / 32) % 2) == 1 then getSub6 ret6F2Arrangement 5 else []; s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5
end
end TriadFrontier.LinearRankSoundness
namespace TriadFrontier.PIRProtocol
open TriadFrontier.AlgebraCore
open TriadFrontier.KoszulTensor
@[expose] public section
def matVec {R : Type} [CommRing R] (n : Nat) (A : Nat → Nat → R) (v : Nat → R) (i : Nat) : R := sumR n (fun j => A i j * v j)
def matAdd {R : Type} [CommRing R] (A B : Nat → Nat → R) (i j : Nat) : R := A i j + B i j
def matSub {R : Type} [CommRing R] (A B : Nat → Nat → R) (i j : Nat) : R := A i j - B i j
def MatEq {R : Type} (m n : Nat) (A B : Nat → Nat → R) : Prop := ∀ i j, i < m → j < n → A i j = B i j
def IsMatInv {R : Type} [CommRing R] (d : Nat) (A Ainv : Nat → Nat → R) : Prop := MatEq d d (matMulF d A Ainv) matIdF ∧ MatEq d d (matMulF d Ainv A) matIdF
structure PIRScheme (F : Type) where
  N : Nat
  K : Nat
  D : Nat
  y : Nat
  z : Nat
  g : Nat → Nat → F
  P : Nat → Nat → Nat → F
  Q : Nat → Nat → Nat → F
  C : Nat → Nat → Nat → F
  Dblk : Nat → Nat → Nat → F
structure PIRRand (F : Type) where
  S1    : Nat → Nat → F
  S1inv : Nat → Nat → F
  S2    : Nat → Nat → F
  S2inv : Nat → Nat → F
  R1    : Nat → Nat → Nat → F
  R1inv : Nat → Nat → Nat → F
  R2    : Nat → Nat → Nat → F
  R2inv : Nat → Nat → Nat → F
  H1    : Nat → Nat → Nat → F
  H1inv : Nat → Nat → Nat → F
  H2    : Nat → Nat → Nat → F
  H2inv : Nat → Nat → Nat → F
  L1    : Nat → Nat → Nat → F
  L2    : Nat → Nat → Nat → F
def ValidRand {F : Type} [CommRing F] (sc : PIRScheme F) (r : PIRRand F) : Prop := IsMatInv sc.D r.S1 r.S1inv ∧ IsMatInv sc.D r.S2 r.S2inv ∧ (∀ n, n < sc.N → IsMatInv sc.y (r.R1 n) (r.R1inv n)) ∧ (∀ n, n < sc.N → IsMatInv sc.y (r.R2 n) (r.R2inv n)) ∧ (∀ n, n < sc.N → IsMatInv sc.z (r.H1 n) (r.H1inv n)) ∧ (∀ n, n < sc.N → IsMatInv sc.z (r.H2 n) (r.H2inv n))
def serverStorage {F : Type} [CommRing F] (sc : PIRScheme F) (W : Nat → Nat → F) (n d : Nat) : F := sumR sc.K (fun k => sc.g n k * W k d)
def qBlk1 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (n : Nat) : Nat → Nat → F := let B := if θ then sc.Q n else sc.P n; matMulF sc.D (matMulF sc.y (r.R1 n) B) r.S1
def qBlk2 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (n : Nat) : Nat → Nat → F := let B := if θ then sc.P n else sc.Q n; matMulF sc.D (matMulF sc.y (r.R2 n) B) r.S2
def qBlk3File1 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (n : Nat) : Nat → Nat → F := let C' := if θ then sc.Dblk n else sc.C n; let P' := if θ then sc.Q n else sc.P n; matMulF sc.D (matAdd (matMulF sc.z (r.H1 n) C') (matMulF sc.y (r.L1 n) P')) r.S1
def qBlk3File2 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (n : Nat) : Nat → Nat → F := let D' := if θ then sc.C n else sc.Dblk n; let Q' := if θ then sc.P n else sc.Q n; matMulF sc.D (matAdd (matMulF sc.z (r.H2 n) D') (matMulF sc.y (r.L2 n) Q')) r.S2
def ansBlk1 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (W1 : Nat → Nat → F) (n : Nat) : Nat → F := matVec sc.D (qBlk1 sc θ r n) (serverStorage sc W1 n)
def ansBlk2 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (W2 : Nat → Nat → F) (n : Nat) : Nat → F := matVec sc.D (qBlk2 sc θ r n) (serverStorage sc W2 n)
def ansBlk3 {F : Type} [CommRing F] (sc : PIRScheme F) (θ : Bool) (r : PIRRand F) (W1 W2 : Nat → Nat → F) (n : Nat) : Nat → F := fun i => matVec sc.D (qBlk3File1 sc θ r n) (serverStorage sc W1 n) i + matVec sc.D (qBlk3File2 sc θ r n) (serverStorage sc W2 n) i
def pureIntMat {F : Type} [CommRing F] (sc : PIRScheme F) (row col : Nat) : F := let n := row / sc.y; let i := row % sc.y; let k := col / sc.D; let d := col % sc.D; sc.g n k * sc.Q n i d
def mixedIntMat {F : Type} [CommRing F] (sc : PIRScheme F) (row col : Nat) : F := let n := row / sc.z; let i := row % sc.z; let k := col / sc.D; let d := col % sc.D; sc.g n k * sc.Dblk n i d
def desiredMat {F : Type} [CommRing F] (sc : PIRScheme F) (row col : Nat) : F :=
  let n := row / (sc.y + sc.z)
  let t := row % (sc.y + sc.z)
  let k := col / sc.D
  let d := col % sc.D
  if t < sc.y then sc.g n k * sc.P n t d
  else sc.g n k * sc.C n (t - sc.y) d
def pirDecode {F : Type} [CommRing F] (sc : PIRScheme F)
    (Cancel DecInv : Nat → Nat → F)
    (θ : Bool) (r : PIRRand F)
    (A1 A2 A3 : Nat → Nat → F) (k d : Nat) : F :=
  let u : Nat → Nat → F := fun n => matVec sc.y (r.R1inv n) (A1 n)
  let v : Nat → Nat → F := fun n => matVec sc.y (r.R2inv n) (A2 n)
  let intVec : Nat → F := fun idx =>
    let n := idx / sc.y
    let i := idx % sc.y
    if θ then u n i else v n i
  let intMixed : Nat → Nat → F := fun n i =>
    matVec (sc.N * sc.y) Cancel intVec (n * sc.z + i)
  let w : Nat → Nat → F := fun n =>
    let stripped : Nat → F := fun i =>
      A3 n i - matVec sc.y (r.L1 n) (u n) i - matVec sc.y (r.L2 n) (v n) i -
        if θ then matVec sc.z (r.H1 n) (intMixed n) i
        else matVec sc.z (r.H2 n) (intMixed n) i
    if θ then matVec sc.z (r.H2inv n) stripped
    else matVec sc.z (r.H1inv n) stripped
  let desVec : Nat → F := fun row =>
    let n := row / (sc.y + sc.z)
    let t := row % (sc.y + sc.z)
    if t < sc.y then (if θ then v n t else u n t)
    else w n (t - sc.y)
  let scrambled : Nat → F := fun d' =>
    matVec (sc.N * (sc.y + sc.z)) DecInv desVec (k * sc.D + d')
  if θ then matVec sc.D r.S2inv scrambled d
  else matVec sc.D r.S1inv scrambled d
structure FlagIsoWitness (F : Type) where
  M    : Nat → Nat → F
  Minv : Nat → Nat → F
  α    : Nat → Nat → Nat → F
  αinv : Nat → Nat → Nat → F
  γ    : Nat → Nat → Nat → F
  γinv : Nat → Nat → Nat → F
  β    : Nat → Nat → Nat → F
def ValidFlagIso {F : Type} [CommRing F] (sc : PIRScheme F) (inI : Nat → Bool) (w : FlagIsoWitness F) : Prop := IsMatInv sc.D w.M w.Minv ∧ (∀ n, n < sc.N → inI n = true → IsMatInv sc.y (w.α n) (w.αinv n) ∧ IsMatInv sc.z (w.γ n) (w.γinv n) ∧ MatEq sc.y sc.D (matMulF sc.D (sc.P n) w.M) (matMulF sc.y (w.α n) (sc.Q n)) ∧ MatEq sc.z sc.D (matMulF sc.D (sc.C n) w.M) (matAdd (matMulF sc.z (w.γ n) (sc.Dblk n)) (matMulF sc.y (w.β n) (sc.Q n))))
def psiFwd {F : Type} [CommRing F] (sc : PIRScheme F) (inI : Nat → Bool)
    (w : FlagIsoWitness F) (r : PIRRand F) : PIRRand F where
  S1    := matMulF sc.D w.Minv r.S1
  S1inv := matMulF sc.D r.S1inv w.M
  S2    := matMulF sc.D w.M r.S2
  S2inv := matMulF sc.D r.S2inv w.Minv
  R1    := fun n => if inI n then matMulF sc.y (r.R1 n) (w.α n) else r.R1 n
  R1inv := fun n => if inI n then matMulF sc.y (w.αinv n) (r.R1inv n) else r.R1inv n
  R2    := fun n => if inI n then matMulF sc.y (r.R2 n) (w.αinv n) else r.R2 n
  R2inv := fun n => if inI n then matMulF sc.y (w.α n) (r.R2inv n) else r.R2inv n
  H1    := fun n => if inI n then matMulF sc.z (r.H1 n) (w.γ n) else r.H1 n
  H1inv := fun n => if inI n then matMulF sc.z (w.γinv n) (r.H1inv n) else r.H1inv n
  H2    := fun n => if inI n then matMulF sc.z (r.H2 n) (w.γinv n) else r.H2 n
  H2inv := fun n => if inI n then matMulF sc.z (w.γ n) (r.H2inv n) else r.H2inv n
  L1    := fun n => if inI n then
      matAdd (matMulF sc.z (r.H1 n) (w.β n)) (matMulF sc.y (r.L1 n) (w.α n)) else r.L1 n
  L2    := fun n => if inI n then
      matMulF sc.y (matSub (r.L2 n) (matMulF sc.z (matMulF sc.z (r.H2 n) (w.γinv n)) (w.β n))) (w.αinv n)
    else r.L2 n
def psiInv {F : Type} [CommRing F] (sc : PIRScheme F) (inI : Nat → Bool)
    (w : FlagIsoWitness F) (r : PIRRand F) : PIRRand F where
  S1    := matMulF sc.D w.M r.S1
  S1inv := matMulF sc.D r.S1inv w.Minv
  S2    := matMulF sc.D w.Minv r.S2
  S2inv := matMulF sc.D r.S2inv w.M
  R1    := fun n => if inI n then matMulF sc.y (r.R1 n) (w.αinv n) else r.R1 n
  R1inv := fun n => if inI n then matMulF sc.y (w.α n) (r.R1inv n) else r.R1inv n
  R2    := fun n => if inI n then matMulF sc.y (r.R2 n) (w.α n) else r.R2 n
  R2inv := fun n => if inI n then matMulF sc.y (w.αinv n) (r.R2inv n) else r.R2inv n
  H1    := fun n => if inI n then matMulF sc.z (r.H1 n) (w.γinv n) else r.H1 n
  H1inv := fun n => if inI n then matMulF sc.z (w.γ n) (r.H1inv n) else r.H1inv n
  H2    := fun n => if inI n then matMulF sc.z (r.H2 n) (w.γ n) else r.H2 n
  H2inv := fun n => if inI n then matMulF sc.z (w.γinv n) (r.H2inv n) else r.H2inv n
  L1    := fun n => if inI n then
      matMulF sc.y (matSub (r.L1 n) (matMulF sc.z (matMulF sc.z (r.H1 n) (w.γinv n)) (w.β n))) (w.αinv n)
    else r.L1 n
  L2    := fun n => if inI n then
      matAdd (matMulF sc.z (r.H2 n) (w.β n)) (matMulF sc.y (r.L2 n) (w.α n)) else r.L2 n
def RandEq {F : Type} (sc : PIRScheme F) (r1 r2 : PIRRand F) : Prop := MatEq sc.D sc.D r1.S1 r2.S1 ∧ MatEq sc.D sc.D r1.S2 r2.S2 ∧ (∀ n, n < sc.N → MatEq sc.y sc.y (r1.R1 n) (r2.R1 n) ∧ MatEq sc.y sc.y (r1.R2 n) (r2.R2 n) ∧ MatEq sc.z sc.z (r1.H1 n) (r2.H1 n) ∧ MatEq sc.z sc.z (r1.H2 n) (r2.H2 n) ∧ MatEq sc.z sc.y (r1.L1 n) (r2.L1 n) ∧ MatEq sc.z sc.y (r1.L2 n) (r2.L2 n))
end
end TriadFrontier.PIRProtocol
namespace TriadFrontier.PIRF101Cert
open TriadFrontier.AlgebraCore
open TriadFrontier.KoszulTensor
open TriadFrontier.PIRProtocol
@[expose] public section
def ofMod101 (n : Nat) : Fin 101 := ⟨n % 101, Nat.mod_lt _ (by decide)⟩
def f101InvNat (a : Nat) : Nat := let a2  := (a * a) % 101; let a4  := (a2 * a2) % 101; let a8  := (a4 * a4) % 101; let a16 := (a8 * a8) % 101; let a32 := (a16 * a16) % 101; let a64 := (a32 * a32) % 101; let t1  := (a64 * a32) % 101; let t2  := (t1 * a2) % 101; (t2 * a) % 101
def f101Inv (a : Fin 101) : Fin 101 := ofMod101 (f101InvNat a.val)
theorem f101_mul_inv_all :
    ∀ a : Fin 101, a.val ≠ 0 → (a.val * (f101InvNat a.val % 101)) % 101 = 1 := by decide
instance instSimpleFieldFin101 : SimpleField (Fin 101) where
  add a b := ⟨(a.val + b.val) % 101, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + (101 - b.val) % 101) % 101, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 101, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(101 - a.val) % 101, Nat.mod_lt _ (by decide)⟩
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  inv := f101Inv
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % 101 + c.val) % 101 = (a.val + (b.val + c.val) % 101) % 101
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext
    change (a.val + b.val) % 101 = (b.val + a.val) % 101
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext
    change (0 + a.val) % 101 = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    change (a.val + (101 - a.val) % 101) % 101 = 0
    rw [Nat.add_mod_mod]
    have hsum : a.val + (101 - a.val) = 101 := Nat.add_sub_of_le (Nat.le_of_lt a.isLt)
    rw [hsum]
  sub_eq _ _ := rfl
  mul_assoc a b c := by
    apply Fin.ext
    change ((a.val * b.val) % 101 * c.val) % 101 = (a.val * ((b.val * c.val) % 101)) % 101
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext
    change (a.val * b.val) % 101 = (b.val * a.val) % 101
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext
    change (1 * a.val) % 101 = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext
    change (a.val * ((b.val + c.val) % 101)) % 101 = ((a.val * b.val) % 101 + (a.val * c.val) % 101) % 101
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
  zero_ne_one := by decide
  mul_inv_cancel a ha := by
    apply Fin.ext
    have hne : a.val ≠ 0 := fun h => ha (Fin.ext h)
    exact f101_mul_inv_all a hne
def count6 (inI : Nat → Bool) : Nat := (if inI 0 then 1 else 0) + (if inI 1 then 1 else 0) + (if inI 2 then 1 else 0) + (if inI 3 then 1 else 0) + (if inI 4 then 1 else 0) + (if inI 5 then 1 else 0)
end
end TriadFrontier.PIRF101Cert
namespace TriadFrontier.MLWETightness
open TriadFrontier.AlgebraCore
@[expose] public section
def lowerTriDet {R : Type} [CommRing R] (n : Nat) (diag : Nat → R) : R := Nat.rec (1 : R) (fun k ih => ih * diag k) n
def mlweBasisDiag {R : Type} [CommRing R] (m : Nat) (q : R) (i : Nat) : R := if i < m then q else 1
def kannanBasisDiag {R : Type} [CommRing R] (m : Nat) (q : R) (i : Nat) : R := if i < m then q else 1
def dftCoeff {R : Type} [CommRing R] (N : Nat) (ω : R) (f : Nat → R) (freq : Nat) : R := sumR N (fun x => f x * rPow ω (freq * x))
def cbd2Weight : Int → Int
  | -2 => 1
  | -1 => 4
  | 0  => 6
  | 1  => 4
  | 2  => 1
  | _  => 0
def cbd3Weight : Int → Int
  | -3 => 1
  | -2 => 6
  | -1 => 15
  | 0  => 20
  | 1  => 15
  | 2  => 6
  | 3  => 1
  | _  => 0
def covNum (N : Nat) (p a b : Nat → Int) : Int := (sumInt N p) * sumInt N (fun i => p i * a i * b i) - (sumInt N (fun i => p i * a i)) * (sumInt N (fun i => p i * b i))
def dyadic256Weight (x : Int) : Int := if x = 0 then 100 else if x = 1 ∨ x = -1 then 63 else if x = 2 ∨ x = -2 then 14 else if x = 3 ∨ x = -3 then 1 else 0
def varNum (N : Nat) (p a : Nat → Int) : Int := covNum N p a a
def dyadic512Weight (x : Int) : Int := if x = -4 ∨ x = 4 then 1 else if x = -3 ∨ x = 3 then 8 else if x = -2 ∨ x = 2 then 44 else if x = -1 ∨ x = 1 then 120 else if x = 0 then 166 else 0
def sumNatML (N : Nat) (f : Nat → Nat) : Nat := Nat.rec (0 : Nat) (fun n ih => ih + f n) N
def intAbs (z : Int) : Int := if 0 ≤ z then z else -z
def dyadic1024AWeight (x : Int) : Int := if x = -3 ∨ x = 3 then 4 else if x = -2 ∨ x = 2 then 57 else if x = -1 ∨ x = 1 then 248 else if x = 0 then 406 else 0
def dyadic1024BWeight (x : Int) : Int := if x = -4 ∨ x = 4 then 1 else if x = -3 ∨ x = 3 then 17 else if x = -2 ∨ x = 2 then 90 else if x = -1 ∨ x = 1 then 239 else if x = 0 then 330 else 0
def prodNatPow (N : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | m + 1, idx => prodNatPow N f m (idx / N) * f (idx % N)
def dyadic16384AWeight (x : Int) : Int := if x = -3 ∨ x = 3 then 67 else if x = -2 ∨ x = 2 then 904 else if x = -1 ∨ x = 1 then 3973 else if x = 0 then 6496 else 0
def dyadic16384BWeight (x : Int) : Int := if x = -5 ∨ x = 5 then 1 else if x = -4 ∨ x = 4 then 25 else if x = -3 ∨ x = 3 then 267 else if x = -2 ∨ x = 2 then 1409 else if x = -1 ∨ x = 1 then 3824 else if x = 0 then 5332 else 0
end
end TriadFrontier.MLWETightness
namespace TriadFrontier.ComplexityTriad
open TriadFrontier.AlgebraCore
@[expose] public section
def boolToF {F : Type} [SimpleField F] (b : Bool) : F := if b then 1 else 0
def updateAt {F : Type} {n : Nat} (x : Fin n → F) (i : Fin n) (v : F) : Fin n → F := fun j => if j = i then v else x j
def IsMultilinear {F : Type} [SimpleField F] {n : Nat} (g : (Fin n → F) → F) : Prop := ∀ (x : Fin n → F) (i : Fin n) (t : F), g (updateAt x i t) = (1 - t) * g (updateAt x i 0) + t * g (updateAt x i 1)
def mle {F : Type} [SimpleField F] : {n : Nat} → ((Fin n → Bool) → F) → ((Fin n → F) → F)
  | 0, f, _ => f (fun i => nomatch i)
  | n + 1, f, x =>
    let f0 : (Fin n → Bool) → F := fun bs => f (Fin.cases false bs)
    let f1 : (Fin n → Bool) → F := fun bs => f (Fin.cases true bs)
    let tail : Fin n → F := fun j => x j.succ
    (1 - x 0) * mle f0 tail + x 0 * mle f1 tail
def hammingDist {α : Type} [DecidableEq α] : List α → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a = b then 0 else 1) + hammingDist as bs
def mlkemCompress1 (x : Int) : Int := ((4 * ((x % 3329 + 3329) % 3329) + 3329) / 6658) % 2
def countBool : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => countBool k p + (if p k then 1 else 0)
end
end TriadFrontier.ComplexityTriad
namespace TriadFrontier.AlgebraicComplexity
open TriadFrontier.AlgebraCore
open TriadFrontier.KoszulTensor
open TriadFrontier.BrockettDobkin
@[expose] public section
def uniNonZero {F : Type} [SimpleField F] : List F → Prop
  | [] => False
  | c :: cs => c ≠ 0 ∨ uniNonZero cs
def ListNodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → y ≠ x) ∧ ListNodup xs
inductive MPoly (F : Type) : Nat → Type where
  | const : F → MPoly F 0
  | zero  : {n : Nat} → MPoly F (n + 1)
  | cons  : {n : Nat} → MPoly F n → MPoly F (n + 1) → MPoly F (n + 1)
def mpEval {F : Type} [SimpleField F] : {n : Nat} → MPoly F n → (Fin n → F) → F
  | 0, MPoly.const c, _ => c
  | _ + 1, MPoly.zero, _ => 0
  | n + 1, MPoly.cons c cs, a =>
    mpEval c (fun i => a ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) +
    a ⟨0, Nat.zero_lt_succ n⟩ * mpEval cs a
def mpNonZero {F : Type} [SimpleField F] : {n : Nat} → MPoly F n → Prop
  | 0, MPoly.const c => c ≠ 0
  | _ + 1, MPoly.zero => False
  | _ + 1, MPoly.cons c cs => mpNonZero c ∨ mpNonZero cs
def mpDegLe {F : Type} [SimpleField F] : {n : Nat} → Nat → MPoly F n → Prop
  | 0, _, MPoly.const _ => True
  | _ + 1, _, MPoly.zero => True
  | _ + 1, 0, MPoly.cons c cs => mpDegLe 0 c ∧ ¬ mpNonZero cs
  | _ + 1, d + 1, MPoly.cons c cs => mpDegLe (d + 1) c ∧ mpDegLe d cs
def sumGrid {α : Type} (S : List α) : {n : Nat} → ((Fin n → α) → Nat) → Nat
  | 0, g => g (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | n + 1, g =>
    let rec go : List α → Nat
      | [] => 0
      | x :: xs =>
        sumGrid S (n := n) (fun a' => g (fun i =>
          if h : i.val = 0 then x else a' ⟨i.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h) (Nat.lt_of_lt_of_eq i.isLt (Nat.add_comm n 1))⟩)) + go xs
    go S
noncomputable def countGridRoots {F : Type} [SimpleField F] (S : List F) {n : Nat} (f : (Fin n → F) → F) : Nat := sumGrid S (fun a => @ite _ (f a = 0) (Classical.propDecidable _) 1 0)
end
end TriadFrontier.AlgebraicComplexity
namespace TriadFrontier.ShannonCapacity
open TriadFrontier.AlgebraCore
open TriadFrontier.KoszulTensor
@[expose] public section
def digit (n x d : Nat) : Nat := (x / n ^ d) % n
def strongPowAdjGo (n : Nat) (adj : Nat → Nat → Bool) (x y t : Nat) : Bool :=
  Nat.rec true (fun d ih =>
    let xd := digit n x d; let yd := digit n y d
    (xd == yd || adj xd yd) && ih) t
def strongPowAdj (n : Nat) (adj : Nat → Nat → Bool) (t x y : Nat) : Bool := if x == y then false else strongPowAdjGo n adj x y t
def IsIndepSet (N : Nat) (adj : Nat → Nat → Bool) (k : Nat) (f : Nat → Nat) : Prop := (∀ i, i < k → f i < N) ∧ (∀ i j, i < k → j < k → i ≠ j → f i ≠ f j) ∧ (∀ i j, i < k → j < k → i ≠ j → adj (f i) (f j) = false)
def FitsGraph {F : Type} [SimpleField F] (n : Nat) (adj : Nat → Nat → Bool) (M : Nat → Nat → F) : Prop := (∀ i, i < n → M i i ≠ 0) ∧ (∀ i j, i < n → j < n → i ≠ j → adj i j = false → M i j = 0)
def c5Adj (i j : Nat) : Bool := let d1 := (i + 5 - j % 5) % 5; let d2 := (j + 5 - i % 5) % 5; (d1 == 1) || (d2 == 1)
def c7Adj (i j : Nat) : Bool := let d1 := (i + 7 - j % 7) % 7; let d2 := (j + 7 - i % 7) % 7; (d1 == 1) || (d2 == 1)
end
end TriadFrontier.ShannonCapacity
namespace TriadFrontier.PaleyCapacity
open TriadFrontier.AlgebraCore
open TriadFrontier.ShannonCapacity
@[expose] public section
def adjInt (adj : Nat → Nat → Bool) (i j : Nat) : Int := if adj i j then 1 else 0
def deltaInt (i j : Nat) : Int := if i = j then 1 else 0
def sumIntC (n : Nat) (f : Nat → Int) : Int := Nat.rec (0 : Int) (fun k ih => ih + f k) n
def IsConferenceGraph (k : Nat) (adj : Nat → Nat → Bool) : Prop :=
  let p := 4 * k + 1
  1 ≤ k ∧
  (∀ i j, i < p → j < p → adj i j = adj j i) ∧
  (∀ i, i < p → adj i i = false) ∧
  (∀ i, i < p → sumIntC p (fun r => adjInt adj i r) = (2 * k : Int)) ∧
  (∀ i j, i < p → j < p →
    sumIntC p (fun r => adjInt adj i r * adjInt adj r j) + adjInt adj i j - (k : Int) * deltaInt i j = (k : Int))
def IsSelfCompMap (n : Nat) (adj : Nat → Nat → Bool) (φ : Nat → Nat) : Prop := (∀ x, x < n → φ x < n) ∧ (∀ x y, x < n → y < n → x ≠ y → φ x ≠ φ y) ∧ (∀ x y, x < n → y < n → x ≠ y → adj (φ x) (φ y) = !adj x y)
def isQuadRes (p d : Nat) : Bool := (List.range p).any (fun x => x != 0 && (x * x) % p == d)
def paleyAdj (p i j : Nat) : Bool := if i == j then false else isQuadRes p ((i + p - j % p) % p)
def paley13Adj (i j : Nat) : Bool := paleyAdj 13 i j
def paley17Adj (i j : Nat) : Bool := paleyAdj 17 i j
end
end TriadFrontier.PaleyCapacity
namespace TriadFrontier.Challenge
open TriadFrontier.AlgebraCore
open TriadFrontier.PIRCertificates
open TriadFrontier.PIRLinearCerts
open TriadFrontier.PIRKoszul
open TriadFrontier.LinearRankSoundness
open TriadFrontier.PIRProtocol
open TriadFrontier.PIRF101Cert
open TriadFrontier.MLWETightness
open TriadFrontier.ComplexityTriad
open TriadFrontier.KoszulTensor
open TriadFrontier.BrockettDobkin
open TriadFrontier.AlgebraicComplexity
open TriadFrontier.ShannonCapacity
open TriadFrontier.PaleyCapacity
@[expose] public section
def T1a_KoszulVeroneseRankIdentity : Prop := (∀ (R : Type) [CommRing R] (T r : Nat) (α : R), r + 1 < T → dotR T (momentVec α) (shiftedDiffVec α r) = 0) ∧ (∀ (T Tp K : Nat), 1 ≤ T → 1 ≤ Tp → Tp ≤ T → Tp ≤ K → K * chooseNat T Tp = koszulLambda T Tp K + (K - Tp) * chooseNat (T - 1) Tp) ∧ (3 * koszulLambda 3 1 3 + 3 * koszulLambda 3 2 3 + 1 * koszulLambda 3 3 3 = 42 ∧ 60 * 7 > 4 * (60 + 42) ∧ 10 * (60 + 42) = 17 * 60)
def T1b_UniversalKoszulDominationOverLFSR : Prop := (∀ E K T : Nat, koszulDen E K T = koszulDen E T K) ∧ (∀ E K T : Nat, ((E : Int) * E * ((E : Int) - 1)) * lfsrDen E K T - ((E : Int) * E) * koszulDen E K T = ((K : Int) - 1) * ((T : Int) - 1) * ((E : Int) * E)) ∧ (∀ E K T : Nat, 1 ≤ E → 2 ≤ K → 2 ≤ T → ((E : Int) * E) * koszulDen E K T < ((E : Int) * E * ((E : Int) - 1)) * lfsrDen E K T) ∧ (∀ P M E K T : Nat, 1 ≤ P → P < M → 2 ≤ E → 2 ≤ K → 2 ≤ T →
    let numK : Int := (P : Int) * E * (E - 1)
    let denK : Int := (P : Int) * E * (E - 1) + ((M : Int) - P) * (((K : Int) + T - 1) * E - (K : Int) * T)
    let numL : Int := (P : Int) * E
    let denL : Int := (P : Int) * E + ((M : Int) - P) * ((K : Int) + T - 1)
    numK * denL - numL * denK = (P : Int) * ((M : Int) - P) * E * ((K : Int) - 1) * ((T : Int) - 1) ∧
numL * denK < numK * denL) ∧ (∀ E : Nat, koszulDen E 2 2 = (E : Int) * E + 2 * E - 4) ∧ (∀ K : Nat, koszulDen (K + 1) K 2 = 2 * (K : Int) * K + K + 1)
def T1c_ByzantineRobustCapacityAndF11Certificate : Prop := (∀ (C Mtot E D sumSub L num den : Nat), 0 < C → Mtot * sumSub = C * E * D → C * L * den ≤ sumSub * num → Mtot * L * den ≤ E * D * num) ∧ (∀ K : Nat, 2 ≤ K → K + 1 < 2 * K ∧ koszulDen (K + 1) K 2 = 2 * ((K : Int) + 1) * (K + 1) - 3 * (K + 1) + 2) ∧ (checkF11ByzantineRate25 = true ∧ 2 * 21 > 8 * 5)
def T1d_FlagPrivacyAndFeasibilityDimensions : Prop := (∀ E : Nat, 1 ≤ E → ((3 * E - 4) + E ≤ E * (E - 1) ↔ 4 ≤ E)) ∧ (∀ E K σ μ : Nat, 1 ≤ K → K + 1 ≤ E → K * σ + (K + 1) * μ ≤ E * μ + K * σ ∧ (K * σ + (K + 1) * μ = E * μ + K * σ ↔ (μ = 0 ∨ E = K + 1))) ∧ (∀ E : Nat, 3 ≤ E → ((4 * E - 6) + 2 * E ≤ E * (E - 1) ↔ 6 ≤ E))
def T1e_UnconditionedShannonIngletonBarrier : Prop := checkAllOrbitMonotone = true ∧ checkAll330OrbitsSubmod = true ∧ checkPIREqualities = true ∧ checkAll1485SingletonIngletons = true ∧ (4 * hUncond 256 * 8 = 13 * 128 ∧ 8 * 5 > 3 * 13)
def T1f_ProjectiveP3LinearImpossibility : Prop := ∀ (F : Type) [SimpleField F] (u1 v1 u2 v2 u3 v3 u4 v4 : Vec4 F) (p12 p13 p14 p23 p24 p34 : Vec4 F), Nonzero4 p12 → InSpan2 u1 v1 p12 → InSpan2 u2 v2 p12 → Nonzero4 p13 → InSpan2 u1 v1 p13 → InSpan2 u3 v3 p13 → Nonzero4 p14 → InSpan2 u1 v1 p14 → InSpan2 u4 v4 p14 → Nonzero4 p23 → InSpan2 u2 v2 p23 → InSpan2 u3 v3 p23 → Nonzero4 p24 → InSpan2 u2 v2 p24 → InSpan2 u4 v4 p24 → Nonzero4 p34 → InSpan2 u3 v3 p34 → InSpan2 u4 v4 p34 → (∃ w : Vec4 F, Nonzero4 w ∧ InSpan2 u1 v1 w ∧ InSpan2 u2 v2 w ∧ InSpan2 u3 v3 w ∧ InSpan2 u4 v4 w) ∨ (∃ a b c : Vec4 F, (∀ x, InSpan2 u1 v1 x → InSpan3 a b c x) ∧ (∀ x, InSpan2 u2 v2 x → InSpan3 a b c x) ∧ (∀ x, InSpan2 u3 v3 x → InSpan3 a b c x) ∧ (∀ x, InSpan2 u4 v4 x → InSpan3 a b c x))
def T2a_DeterminantIdealSecretIndependence : Prop := ∀ (R : Type) [CommRing R] (m k : Nat) (q u uInv : R), u * uInv = 1 → lowerTriDet (m + k) (mlweBasisDiag m q) = rPow q m ∧ lowerTriDet (m + k + 1) (kannanBasisDiag m q) = rPow q m ∧ uInv * (u * lowerTriDet (m + k + 1) (kannanBasisDiag m q)) = rPow q m
def T2b_ChenStep9AntiPeriodicDFTCancellation : Prop := (∀ (R : Type) [CommRing R] (D : Nat) (ω : R) (f : Nat → R) (k : Nat), rPow ω D = -(1 : R) → (∀ x, x < D → f (D + x) = -(f x)) → dftCoeff (D + D) ω f (2 * k) = 0) ∧ (∀ (a b x : Nat),
    let c := 2 * a + 1
    let D := 2 * b + 1
    c * ((x + D) * (x + D)) = c * (x * x) + D * (c * (2 * x + D)) ∧
(c * (2 * x + D)) % 2 = 1)
def T2c_MLKEMCBDRenyiCliff : Prop := (cbd2Weight (-2) + cbd2Weight (-1) + cbd2Weight 0 + cbd2Weight 1 + cbd2Weight 2 = 16 ∧ 4 * cbd2Weight (-2) + 1 * cbd2Weight (-1) + 0 * cbd2Weight 0 + 1 * cbd2Weight 1 + 4 * cbd2Weight 2 = 16 ∧ 16 * cbd2Weight (-2) + 1 * cbd2Weight (-1) + 0 * cbd2Weight 0 + 1 * cbd2Weight 1 + 16 * cbd2Weight 2 = 40 ∧ cbd3Weight (-3) + cbd3Weight (-2) + cbd3Weight (-1) + cbd3Weight 0 + cbd3Weight 1 + cbd3Weight 2 + cbd3Weight 3 = 64 ∧ 9 * cbd3Weight (-3) + 4 * cbd3Weight (-2) + 1 * cbd3Weight (-1) + 1 * cbd3Weight 1 + 4 * cbd3Weight 2 + 9 * cbd3Weight 3 = 96 ∧ 81 * cbd3Weight (-3) + 16 * cbd3Weight (-2) + 1 * cbd3Weight (-1) + 1 * cbd3Weight 1 + 16 * cbd3Weight 2 + 81 * cbd3Weight 3 = 384) ∧ (∀ (F : Type) [SimpleField F] (n k : Nat) (ζ : F), rPow ζ n = -(1 : F) → rPow ζ (2 * k) ≠ 1 → sumR n (fun j => rPow ζ (2 * k * j)) = 0) ∧ (1289 * 2048 > 4 * (518 * 1024) ∧ 1289 * 2048 * 10 > 49 * (518 * 1024) ∧ 1289 * 1536 * 10 > 37 * (518 * 1024))
def T2d_QGTLShiftedLWEBerryCurvature : Prop := (∀ (N : Nat) (p x : Nat → Int) (e0 c : Int), covNum N p x (fun i => (x i - e0) * (x i - e0) - c) = covNum N p x (fun i => (x i - e0) * (x i - e0))) ∧ (∀ (M : Nat) (p : Int → Int), (∀ k : Int, p (-k) = p k) →
    let x : Nat → Int := fun i => (i : Int) - (M : Int)
    let pf : Nat → Int := fun i => p (x i)
    covNum (2 * M + 1) pf x (fun i => x i * x i) = 0) ∧
  (let x : Nat → Int := fun i => (i : Int) - 2
   let pf : Nat → Int := fun i => cbd2Weight (x i)
   covNum 5 pf x (fun i => (x i - 1) * (x i - 1)) = -512 ∧
covNum 5 pf x (fun i => (x i - 1) * (x i - 1)) ≠ 0)
def T3a_AlgebrizationMultilinearExtensionUniqueness : Prop := ∀ (F : Type) [SimpleField F] (n : Nat) (f : (Fin n → Bool) → F), IsMultilinear (mle f) ∧ (∀ b : Fin n → Bool, mle f (fun i => boolToF (b i)) = f b) ∧ (∀ g : (Fin n → F) → F, IsMultilinear g → (∀ b : Fin n → Bool, g (fun i => boolToF (b i)) = f b) → ∀ x : Fin n → F, g x = mle f x)
def T3b_LWEToNaturalProofsObstruction : Prop := ∀ (U K A_rand A_prf num den epsNum epsDen : Nat), 0 < U → 0 < K → 0 < den → 0 < epsDen → A_prf = 0 → A_rand * den ≥ U * num → epsNum * den ≤ num * epsDen → (K * A_rand - U * A_prf) * den ≥ K * U * num ∧ ¬ ((K * A_rand - U * A_prf) * epsDen < K * U * epsNum)
def T3c_KatzTrevisanByzantinePIRToLDC : Prop := ∀ (α M : Type) [DecidableEq α] (N B : Nat) (Enc : M → List α) (Dec : List α → M), (∀ m, (Enc m).length = N) → (∀ m r, r.length = N → hammingDist (Enc m) r ≤ B → Dec r = m) → (∀ m1 m2, m1 ≠ m2 → 2 * B + 1 ≤ hammingDist (Enc m1) (Enc m2))
def T3d_MLWESingleServerPIRNoiseCeiling : Prop := (∀ (x : Int), mlkemCompress1 x = ((2 * ((x % 3329 + 3329) % 3329) + 1664) / 3329) % 2) ∧ (∀ (e : Int), -832 ≤ e → e ≤ 832 → mlkemCompress1 e = 0) ∧ (∀ (e : Int), -832 ≤ e → e ≤ 831 → mlkemCompress1 (1665 + e) = 1) ∧ (mlkemCompress1 833 = 1 ∧ mlkemCompress1 (1665 + 832) = 0) ∧ (∀ (bStep M : Nat), 0 < bStep → 831 / bStep < M → 832 ≤ M * bStep)
def T1g_ZhangYeungReductionAndMFileKoszul : Prop := (∀ (H : Nat → Int) (a b c d : Nat), zhangYeungQ H a b c d = ingletonQ H c d a b + condI H a c d + condI H a d c + condI H c d a) ∧ (∀ (H : Nat → Int) (a b c d : Nat), 0 ≤ ingletonQ H c d a b → 0 ≤ condI H a c d → 0 ≤ condI H a d c → 0 ≤ condI H c d a → 0 ≤ zhangYeungQ H a b c d) ∧ (∀ E K T : Nat, koszulMFileDen 2 E K T = koszulDen E K T) ∧ (∀ M E K T : Nat, koszulMFileDen M E K T = koszulMFileDen M E T K) ∧ (∀ M K T : Nat, 3 ≤ M → 2 ≤ K → 2 ≤ T → K + 1 < K * T ∧ 0 < koszulMFileDen M (K + 1) K T) ∧ (koszulMFileDen 3 3 2 2 = 16 ∧ 3 * 2 * 8 = 3 * 16)
def T2e_Dyadic256RenyiFloorAndQGTLPSD : Prop := (∀ (N : Nat) (M : Int) (p q w : Nat → Int), 0 < M → (∀ i, i < N → 0 ≤ w i ∧ w i * q i = M) → M * (sumInt N p) * (sumInt N p) ≤ (sumInt N q) * (sumInt N (fun i => p i * p i * w i))) ∧ (dyadic256Weight (-3) + dyadic256Weight (-2) + dyadic256Weight (-1) + dyadic256Weight 0 + dyadic256Weight 1 + dyadic256Weight 2 + dyadic256Weight 3 = 256 ∧ 9 * dyadic256Weight (-3) + 4 * dyadic256Weight (-2) + 1 * dyadic256Weight (-1) + 1 * dyadic256Weight 1 + 4 * dyadic256Weight 2 + 9 * dyadic256Weight 3 = 256 ∧ 81 * dyadic256Weight (-3) + 16 * dyadic256Weight (-2) + 1 * dyadic256Weight (-1) + 1 * dyadic256Weight 1 + 16 * dyadic256Weight 2 + 81 * dyadic256Weight 3 = 736 ∧ 21383 * 176 < 378421 * 10 ∧ 3 * 32 < 15 * 8 ∧ 15 * 2 < 1 * 32) ∧ (∀ (N : Nat) (p a b : Nat → Int), (∀ i, i < N → 0 ≤ p i) → covNum N p a b * covNum N p a b ≤ varNum N p a * varNum N p b)
def T2f_UniversalTwistedDFTSelectionRule : Prop := ∀ (R : Type) [CommRing R] (m D r k : Nat) (ω ζ : R) (f : Nat → R), rPow ω D = ζ → (∀ q x, q < m → x < D → f (q * D + x) = rPow ζ (q * r) * f x) → sumR m (fun q => rPow ζ (q * (r + k))) = 0 → dftCoeff (m * D) ω f k = 0
def T3e_KoszulFlatteningTensorRankBridge : Prop := (∀ (F : Type) [SimpleField F] (r : Nat), HasTensorRankAtMost 4 4 4 r (fun a b c => intToR (R := F) (matMul2Tensor a b c)) → 6 ≤ r) ∧ (∀ (F : Type) [SimpleField F] (r : Nat), HasTensorRankAtMost 3 3 3 r (fun a b c => intToR (R := F) (tensor3Bin a b c)) → 5 ≤ r)
def T3f_ShannonCountingAndLDCSmoothness : Prop := (∀ (C M : Nat) (eval : Fin C → Fin M), C < M → ∃ f : Fin M, ∀ c : Fin C, eval c ≠ f) ∧ (∀ (N q S τ : Nat) (cnt : Nat → Nat) (isHeavy : Nat → Bool), sumNat N cnt ≤ q * S → (∀ i, i < N → isHeavy i = true → τ ≤ cnt i) → countBool N isHeavy * τ ≤ q * S)
def T1h_InfiniteNonShannonConeAndContraction : Prop := (∀ (H : Nat → Int) (a b c d : Nat) (α c1 c2 c3 c4 c5 c6 : Nat), 0 ≤ ingletonQ H c d a b → 0 ≤ condI H a c d → 0 ≤ condI H a d c → 0 ≤ condI H c d a → 0 ≤ condI H b c d → 0 ≤ condI H b d c → 0 ≤ condI H c d b → 0 ≤ nonShannonConeQ H a b c d α c1 c2 c3 c4 c5 c6) ∧ (∀ (H : Nat → Int) (a b c d : Nat), matusFamilyQ H a b c d 1 = zhangYeungQ H a b c d) ∧ (∀ (H : Nat → Int) (a b c d s : Nat), 0 ≤ ingletonQ H c d a b → 0 ≤ condI H a c d → 0 ≤ condI H a d c → 0 ≤ condI H c d a → 0 ≤ condI H b c d → 0 ≤ matusFamilyQ H a b c d s) ∧ (∀ (E K T j : Nat), 2 ≤ E → 2 ≤ K → 2 ≤ T → K ≤ E → T ≤ E → 1 ≤ j →
    let numKV : Int := ((K : Int) + T - 1) * E - (K : Int) * T
    let denKV : Int := (E : Int) * ((E : Int) - 1)
    let numLF : Int := (K : Int) + T - 1
    let denLF : Int := (E : Int)
    numLF * denKV - numKV * denLF = ((K : Int) - 1) * ((T : Int) - 1) * E ∧
(numKV * denLF) ^ j < (numLF * denKV) ^ j) ∧ (9 * 37 > 16 * 19)
def T2g_QGTLRenyiVariationalBridgeAndDyadic512 : Prop := (∀ (N : Nat) (M : Int) (p q w φ : Nat → Int), 0 < M → (∀ i, i < N → 0 < q i ∧ 0 ≤ w i ∧ w i * q i = M) →
    let P := sumInt N p
    let Q := sumInt N q
    let Sφq := sumInt N (fun i => q i * φ i)
    let Sφp := sumInt N (fun i => p i * φ i)
    let φt : Nat → Int := fun i => Q * φ i - Sφq
    M * Q * (Q * Sφp - P * Sφq) * (Q * Sφp - P * Sφq) ≤
sumInt N (fun i => q i * φt i * φt i) * (Q * sumInt N (fun i => p i * p i * w i) - M * P * P)) ∧ (dyadic512Weight (-4) + dyadic512Weight (-3) + dyadic512Weight (-2) + dyadic512Weight (-1) + dyadic512Weight 0 + dyadic512Weight 1 + dyadic512Weight 2 + dyadic512Weight 3 + dyadic512Weight 4 = 512 ∧ 16 * dyadic512Weight (-4) + 9 * dyadic512Weight (-3) + 4 * dyadic512Weight (-2) + 1 * dyadic512Weight (-1) + 1 * dyadic512Weight 1 + 4 * dyadic512Weight 2 + 9 * dyadic512Weight 3 + 16 * dyadic512Weight 4 = 768 ∧ 256 * dyadic512Weight (-4) + 81 * dyadic512Weight (-3) + 16 * dyadic512Weight (-2) + 1 * dyadic512Weight (-1) + 1 * dyadic512Weight 1 + 16 * dyadic512Weight 2 + 81 * dyadic512Weight 3 + 256 * dyadic512Weight 4 = 3456 ∧ 3456 * 4 = 27 * 512 ∧ 5 * 2 < 1 * 12 ∧ 5921 * 128 < 76298 * 10)
def T3g_AllMKoszulMatMulLowerBound : Prop := (∀ (F : Type) [SimpleField F] (m r : Nat), 2 ≤ m → HasTensorRankAtMost (m * m) (m * m) (m * m) r (fun a b c => intToR (R := F) (matMulTensor m a b c)) → m * m + 2 ≤ r) ∧ (∀ (m : Nat), 2 ≤ m → (m * m - m + 1) * (m * m + m - 1) < m * m * (m * m))
def T3h_StrassenWinogradExactRankSeven : Prop := (∀ (F : Type) [SimpleField F], HasTensorRankAtMost 4 4 4 7 (fun a b c => intToR (R := F) (matMul2Tensor a b c))) ∧ (∀ (F : Type) [SimpleField F] (r : Nat), HasTensorRankAtMost 4 4 4 r (fun a b c => intToR (R := F) (matMul2Tensor a b c)) → 7 ≤ r)
def T1i_Total4VarEntropicAnd5ObjLinearBarrier : Prop := (∀ (c : Nat → Int), (∀ r, r < 23 →
      let sp := linRay4Spec.getD r (2, [])
      0 ≤ evalFunc4 c (subspaceRank4 sp.1 sp.2)) →
∀ ci, ci < 24 → 0 ≤ evalFunc4 c (fun m => canonProf4At ci (m - 1))) ∧ (∀ (c : Nat → Int), (∀ subs : List (List (List Nat)), 0 ≤ evalFunc5 c (subspaceRank5 2 subs)) → 0 ≤ evalFunc5 c (hUncondMarg5 (retObjMask 0) (retObjMask 2) (retObjMask 3) (retObjMask 4) (retObjMask 5)) ∧ 0 ≤ evalFunc5 c (hUncondMarg5 (retObjMask 1) (retObjMask 2) (retObjMask 3) (retObjMask 4) (retObjMask 5)) ∧ (∀ t ∈ ([(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)] : List (Nat × Nat × Nat)), 0 ≤ evalFunc5 c (hUncondMarg5 (retObjMask 0) (retObjMask 1) (retObjMask t.1) (retObjMask t.2.1) (retObjMask t.2.2)))) ∧ (checkLinRay4Exact = true ∧ checkCanonDecomp4 = true ∧ checkAll510Marg4 = true ∧ checkQuadEnum495and15 = true ∧ checkAll6RetMarg5 = true)
def T2h_AllOrderRenyiHolderTVAndDyadic1024 : Prop := (∀ (N m M : Nat) (p q w : Nat → Nat), 0 < M → (∀ i, i < N → w i * q i = M) → M ^ m * (sumNatML N p) ^ (m + 1) ≤ (sumNatML N q) ^ m * sumNatML N (fun i => p i ^ (m + 1) * w i ^ m)) ∧ (∀ (N : Nat) (M : Int) (p q w : Nat → Int), 0 < M → (∀ i, i < N → 0 < q i ∧ 0 ≤ w i ∧ w i * q i = M) →
    let P := sumInt N p
    let Q := sumInt N q
    let Sabs := sumInt N (fun i => intAbs (Q * p i - P * q i))
    M * Sabs * Sabs ≤ Q * Q * (Q * sumInt N (fun i => p i * p i * w i) - M * P * P)) ∧
(dyadic1024AWeight (-3) + dyadic1024AWeight (-2) + dyadic1024AWeight (-1) + dyadic1024AWeight 0 + dyadic1024AWeight 1 + dyadic1024AWeight 2 + dyadic1024AWeight 3 = 1024 ∧ 9 * dyadic1024AWeight (-3) + 4 * dyadic1024AWeight (-2) + 1 * dyadic1024AWeight (-1) + 1 * dyadic1024AWeight 1 + 4 * dyadic1024AWeight 2 + 9 * dyadic1024AWeight 3 = 1024 ∧ 81 * dyadic1024AWeight (-3) + 16 * dyadic1024AWeight (-2) + 1 * dyadic1024AWeight (-1) + 1 * dyadic1024AWeight 1 + 16 * dyadic1024AWeight 2 + 81 * dyadic1024AWeight 3 = 2968 ∧ 2968 * 128 = 371 * 1024 ∧ 15 * 512 < 243 * 32 ∧ 243 * 2 < 512 ∧ 8672 * 77 < 67150 * 10 ∧ 1509 * 25 < 37842 ∧ 9100 * 11 < 100920) ∧ (dyadic1024BWeight (-4) + dyadic1024BWeight (-3) + dyadic1024BWeight (-2) + dyadic1024BWeight (-1) + dyadic1024BWeight 0 + dyadic1024BWeight 1 + dyadic1024BWeight 2 + dyadic1024BWeight 3 + dyadic1024BWeight 4 = 1024 ∧ 16 * dyadic1024BWeight (-4) + 9 * dyadic1024BWeight (-3) + 4 * dyadic1024BWeight (-2) + 1 * dyadic1024BWeight (-1) + 1 * dyadic1024BWeight 1 + 4 * dyadic1024BWeight 2 + 9 * dyadic1024BWeight 3 + 16 * dyadic1024BWeight 4 = 1536 ∧ 256 * dyadic1024BWeight (-4) + 81 * dyadic1024BWeight (-3) + 16 * dyadic1024BWeight (-2) + 1 * dyadic1024BWeight (-1) + 1 * dyadic1024BWeight 1 + 16 * dyadic1024BWeight 2 + 81 * dyadic1024BWeight 3 + 256 * dyadic1024BWeight 4 = 6624 ∧ 6624 * 32 = 207 * 1024 ∧ 5 * 32 < 15 * 12 ∧ 15 * 2 < 32 ∧ 5591 * 44 < 24770 * 10 ∧ 5948 * 49 < 29520 * 10)
def T3i_BrockettDobkinRectangularAndQuadraticMatMulBound : Prop := (∀ (F : Type) [SimpleField F] (m k p r : Nat), 1 ≤ m → 1 ≤ k → 1 ≤ p → HasTensorRankAtMost (m * k) (k * p) (m * p) r (fun a b c => intToR (R := F) (rectMatMulTensor m k p a b c)) → m * k + m * p - m ≤ r ∧ m * k + k * p - k ≤ r ∧ m * p + k * p - p ≤ r) ∧ (∀ (F : Type) [SimpleField F] (m r : Nat), 1 ≤ m → HasTensorRankAtMost (m * m) (m * m) (m * m) r (fun a b c => intToR (R := F) (matMulTensor m a b c)) → 2 * m * m - m ≤ r) ∧ (∀ (m : Nat), 3 ≤ m → m * m + m < 2 * m * m - m) ∧ (∀ (F : Type) [SimpleField F] (m p r : Nat), 2 ≤ m → 2 ≤ p → HasTensorRankAtMost (m * 2) (2 * p) (m * p) r (fun a b c => intToR (R := F) (rectMatMulTensor m 2 p a b c)) → m * p + 3 ≤ r)
def T3j_ShannonCapacityLovaszC5AndHaemers : Prop := (∀ (F : Type) [SimpleField F] (n r t k : Nat) (adj : Nat → Nat → Bool) (U V M : Nat → Nat → F) (f : Nat → Nat), (∀ i j, i < n → j < n → sumR r (fun s => U i s * V s j) = M i j) → FitsGraph n adj M → IsIndepSet (n ^ t) (strongPowAdj n adj t) k f → k ≤ r ^ t) ∧ (∀ (t k : Nat) (f : Nat → Nat), IsIndepSet (5 ^ t) (strongPowAdj 5 c5Adj t) k f → k * k ≤ 5 ^ t) ∧ (∀ (m : Nat), ∃ f : Nat → Nat, IsIndepSet (5 ^ (2 * m)) (strongPowAdj 5 c5Adj (2 * m)) (5 ^ m) f) ∧ (∀ (m : Nat), ∃ f : Nat → Nat, IsIndepSet (7 ^ (2 * m)) (strongPowAdj 7 c7Adj (2 * m)) (10 ^ m) f) ∧ (∀ (F : Type) [SimpleField F] (r : Nat) (U V M : Nat → Nat → F), (∀ i j, i < 7 → j < 7 → sumR r (fun s => U i s * V s j) = M i j) → FitsGraph 7 c7Adj M → 4 ≤ r) ∧ (∀ (F : Type) [SimpleField F], ∃ (U V M : Nat → Nat → F), (∀ i j, i < 7 → j < 7 → sumR 4 (fun s => U i s * V s j) = M i j) ∧ FitsGraph 7 c7Adj M)
def T1j_Total6ObjF2EntropicRealizabilityBarrier : Prop := (hUncondRet6 0 = 0 ∧ ∀ m : Nat, 1 ≤ m → m ≤ 63 → hUncondRet6 m = 4 * subspaceRank6F2 64 ret6F2Arrangement m) ∧ (∀ c : Nat → Int, (∀ (d : Nat) (subs : List (List (List Nat))), 0 ≤ evalFunc6 c (subspaceRank6F2 d subs)) → 0 ≤ evalFunc6 c hUncondRet6) ∧ (hUncondRet6 1 = 128 ∧ hUncondRet6 4 = 52 ∧ hUncondRet6 60 = 208 ∧ hUncondRet6 61 = 208 ∧ 4 * 52 * 3 < 128 * 5)
def T2i_BaiEngineDPITensorizationAndDyadic16384 : Prop := (∀ (N L M Mout D : Nat) (K : Nat → Nat → Nat) (p q w W : Nat → Nat), 0 < M → (∀ i, i < N → w i * q i = M) → (∀ j, j < L → W j * sumNatML N (fun i => K j i * q i) = Mout) → (∀ i, i < N → sumNatML L (fun j => K j i) = D) → M * sumNatML L (fun j => (sumNatML N (fun i => K j i * p i)) ^ 2 * W j) ≤ Mout * D * sumNatML N (fun i => p i * p i * w i)) ∧ (∀ (N r m : Nat) (p w : Nat → Nat), 0 < N → sumNatML (N ^ m) (fun x => (prodNatPow N p m x) ^ (r + 1) * (prodNatPow N w m x) ^ r) = (sumNatML N (fun i => p i ^ (r + 1) * w i ^ r)) ^ m) ∧ (∀ (N r D M Rmax : Nat) (p q w : Nat → Nat), (∀ i, i < N → w i * q i = M) → (∀ i, i < N → p i * D ≤ Rmax * q i) → D ^ r * sumNatML N (fun i => p i ^ (r + 1) * w i ^ r) ≤ Rmax ^ r * M ^ r * sumNatML N p ∧ D * sumNatML N p ≤ Rmax * sumNatML N q) ∧ (dyadic16384AWeight (-3) + dyadic16384AWeight (-2) + dyadic16384AWeight (-1) + dyadic16384AWeight 0 + dyadic16384AWeight 1 + dyadic16384AWeight 2 + dyadic16384AWeight 3 = 16384 ∧ 9 * dyadic16384AWeight (-3) + 4 * dyadic16384AWeight (-2) + dyadic16384AWeight (-1) + dyadic16384AWeight 1 + 4 * dyadic16384AWeight 2 + 9 * dyadic16384AWeight 3 = 16384 ∧ 81 * dyadic16384AWeight (-3) + 16 * dyadic16384AWeight (-2) + dyadic16384AWeight (-1) + dyadic16384AWeight 1 + 16 * dyadic16384AWeight 2 + 81 * dyadic16384AWeight 3 = 47728 ∧ 47728 * 1024 = 2983 * 16384 ∧ 243 * 4096 < 1959 * 512 ∧ 1959 * 2 < 4096 ∧ 6013 * 111 < 67140 * 10) ∧ (dyadic16384BWeight (-5) + dyadic16384BWeight (-4) + dyadic16384BWeight (-3) + dyadic16384BWeight (-2) + dyadic16384BWeight (-1) + dyadic16384BWeight 0 + dyadic16384BWeight 1 + dyadic16384BWeight 2 + dyadic16384BWeight 3 + dyadic16384BWeight 4 + dyadic16384BWeight 5 = 16384 ∧ 25 * dyadic16384BWeight (-5) + 16 * dyadic16384BWeight (-4) + 9 * dyadic16384BWeight (-3) + 4 * dyadic16384BWeight (-2) + dyadic16384BWeight (-1) + dyadic16384BWeight 1 + 4 * dyadic16384BWeight 2 + 9 * dyadic16384BWeight 3 + 16 * dyadic16384BWeight 4 + 25 * dyadic16384BWeight 5 = 24576 ∧ 625 * dyadic16384BWeight (-5) + 256 * dyadic16384BWeight (-4) + 81 * dyadic16384BWeight (-3) + 16 * dyadic16384BWeight (-2) + dyadic16384BWeight (-1) + dyadic16384BWeight 1 + 16 * dyadic16384BWeight 2 + 81 * dyadic16384BWeight 3 + 256 * dyadic16384BWeight 4 + 625 * dyadic16384BWeight 5 = 110040 ∧ 110040 * 2048 = 13755 * 16384 ∧ 15 * 6144 < 3049 * 32 ∧ 3049 * 2 < 6144 ∧ 5916 * 418 < 24770 * 100)
def T3k_SchwartzZippelAndStrassenSandwich : Prop := (∀ (F : Type) [SimpleField F] (n d : Nat) (S : List F) (P : MPoly F n), ListNodup S → mpNonZero P → mpDegLe d P → S.length * countGridRoots S (mpEval P) ≤ d * S.length ^ n) ∧ (∀ (F : Type) [SimpleField F] (n d : Nat) (S : List F) (P : MPoly F n), ListNodup S → mpNonZero P → mpDegLe d P → d < S.length → ∃ a : Fin n → F, (∀ i, a i ∈ S) ∧ mpEval P a ≠ 0) ∧ (∀ (F : Type) [SimpleField F] (m k p r : Nat), HasTensorRankAtMost (m * k) (k * p) (m * p) r (fun a b c => intToR (R := F) (rectMatMulTensor m k p a b c)) → HasTensorRankAtMost (p * k) (k * m) (p * m) r (fun a b c => intToR (R := F) (rectMatMulTensor p k m a b c))) ∧ (∀ (F : Type) [SimpleField F] (k : Nat), HasTensorRankAtMost (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) (7 ^ k) (fun a b c => intToR (R := F) (matMulTensor (2 ^ k) a b c)) ∧ ∀ r : Nat, HasTensorRankAtMost (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) r (fun a b c => intToR (R := F) (matMulTensor (2 ^ k) a b c)) → 2 * 4 ^ k - 2 ^ k ≤ r)
def T3l_InfinitePaleyConferenceShannonCapacity : Prop := (∀ (k : Nat) (adj : Nat → Nat → Bool), IsConferenceGraph k adj → ∀ (t m : Nat) (f : Nat → Nat), IsIndepSet ((4 * k + 1) ^ t) (strongPowAdj (4 * k + 1) adj t) m f → m * m ≤ (4 * k + 1) ^ t) ∧ (∀ (n : Nat) (adj : Nat → Nat → Bool) (φ : Nat → Nat), 0 < n → IsSelfCompMap n adj φ → ∀ (m : Nat), ∃ f : Nat → Nat, IsIndepSet (n ^ (2 * m)) (strongPowAdj n adj (2 * m)) (n ^ m) f) ∧ ((∀ (t m : Nat) (f : Nat → Nat), IsIndepSet (13 ^ t) (strongPowAdj 13 paley13Adj t) m f → m * m ≤ 13 ^ t) ∧ (∀ (m : Nat), ∃ f : Nat → Nat, IsIndepSet (13 ^ (2 * m)) (strongPowAdj 13 paley13Adj (2 * m)) (13 ^ m) f)) ∧ ((∀ (t m : Nat) (f : Nat → Nat), IsIndepSet (17 ^ t) (strongPowAdj 17 paley17Adj t) m f → m * m ≤ 17 ^ t) ∧ (∀ (m : Nat), ∃ f : Nat → Nat, IsIndepSet (17 ^ (2 * m)) (strongPowAdj 17 paley17Adj (2 * m)) (17 ^ m) f))
def T1k_LinearRankSoundnessAndPIRProtocol : Prop := (∀ (F : Type) [SimpleField F] (d : Nat) (rows : List (Nat → F)) (k1 k2 : Nat), HasSpanDim d rows k1 → HasSpanDim d rows k2 → k1 = k2) ∧ (∀ (d : Nat) (rows : List (List Nat)), HasSpanDim (F := Fin 2) d (rows.map (sparseVec d)) (gf2RankSparse d rows)) ∧ (∀ (d : Nat) (rows : List (List Nat)), (∀ r ∈ rows, r.length = d) → HasSpanDim (F := Fin 2) d (rows.map denseVec2) (matRankModP 2 rows)) ∧ (∀ (d : Nat) (rows : List (List Nat)), (∀ r ∈ rows, r.length = d) → HasSpanDim (F := Fin 3) d (rows.map denseVec3) (matRankModP 3 rows)) ∧ (∀ m : Nat, 1 ≤ m → m ≤ 63 → HasSpanDim (F := Fin 2) 64 ((ret6SubsetRows m).map (sparseVec 64)) (hUncondRet6 m / 4) ∧ 4 * (hUncondRet6 m / 4) = hUncondRet6 m) ∧ (∀ (F : Type) [SimpleField F] (sc : PIRScheme F), 0 < sc.y → 0 < sc.z → 0 < sc.D → ∀ (Cancel DecInv : Nat → Nat → F), MatEq (sc.N * sc.z) (sc.K * sc.D) (matMulF (sc.N * sc.y) Cancel (pureIntMat sc)) (mixedIntMat sc) → MatEq (sc.K * sc.D) (sc.K * sc.D) (matMulF (sc.N * (sc.y + sc.z)) DecInv (desiredMat sc)) matIdF → ∀ (r : PIRRand F), ValidRand sc r → ∀ (W1 W2 : Nat → Nat → F) (θ : Bool) (k d : Nat), k < sc.K → d < sc.D → pirDecode sc Cancel DecInv θ r (ansBlk1 sc θ r W1) (ansBlk2 sc θ r W2) (ansBlk3 sc θ r W1 W2) k d = (if θ then W2 k d else W1 k d)) ∧ (∀ (F : Type) [SimpleField F] (sc : PIRScheme F) (inI : Nat → Bool) (w : FlagIsoWitness F), ValidFlagIso sc inI w → (∀ r, ValidRand sc r → ValidRand sc (psiFwd sc inI w r) ∧ ValidRand sc (psiInv sc inI w r)) ∧ (∀ r, RandEq sc (psiInv sc inI w (psiFwd sc inI w r)) r ∧ RandEq sc (psiFwd sc inI w (psiInv sc inI w r)) r) ∧ (∀ r n, n < sc.N → inI n = true → MatEq sc.y sc.D (qBlk1 sc true (psiFwd sc inI w r) n) (qBlk1 sc false r n) ∧ MatEq sc.y sc.D (qBlk2 sc true (psiFwd sc inI w r) n) (qBlk2 sc false r n) ∧ MatEq sc.z sc.D (qBlk3File1 sc true (psiFwd sc inI w r) n) (qBlk3File1 sc false r n) ∧ MatEq sc.z sc.D (qBlk3File2 sc true (psiFwd sc inI w r) n) (qBlk3File2 sc false r n)))
def T1l_F101CertifiedPIRExistence : Prop := ∃ (sc : PIRScheme (Fin 101)) (Cancel DecInv : Nat → Nat → Fin 101), sc.N = 6 ∧ sc.K = 3 ∧ sc.D = 20 ∧ sc.y = 7 ∧ sc.z = 3 ∧ (sc.K * sc.D) * 7 > (sc.N * (2 * sc.y + sc.z)) * 4 ∧ (∀ (r : PIRRand (Fin 101)), ValidRand sc r → ∀ (W1 W2 : Nat → Nat → Fin 101) (θ : Bool) (k d : Nat), k < sc.K → d < sc.D → pirDecode sc Cancel DecInv θ r (ansBlk1 sc θ r W1) (ansBlk2 sc θ r W2) (ansBlk3 sc θ r W1 W2) k d = (if θ then W2 k d else W1 k d)) ∧ (∀ (inI : Nat → Bool), count6 inI = 3 → ∃ (w : FlagIsoWitness (Fin 101)), ValidFlagIso sc inI w ∧ (∀ r, ValidRand sc r → ValidRand sc (psiFwd sc inI w r) ∧ ValidRand sc (psiInv sc inI w r)) ∧ (∀ r, RandEq sc (psiInv sc inI w (psiFwd sc inI w r)) r ∧ RandEq sc (psiFwd sc inI w (psiInv sc inI w r)) r) ∧ (∀ r n, n < sc.N → inI n = true → MatEq sc.y sc.D (qBlk1 sc true (psiFwd sc inI w r) n) (qBlk1 sc false r n) ∧ MatEq sc.y sc.D (qBlk2 sc true (psiFwd sc inI w r) n) (qBlk2 sc false r n) ∧ MatEq sc.z sc.D (qBlk3File1 sc true (psiFwd sc inI w r) n) (qBlk3File1 sc false r n) ∧ MatEq sc.z sc.D (qBlk3File2 sc true (psiFwd sc inI w r) n) (qBlk3File2 sc false r n)))
def T3m_BlaserFiveHalvesMatMulBound : Prop := (∀ (F : Type) [SimpleField F] (m r : Nat), 1 ≤ m → HasTensorRankAtMost (m * m) (m * m) (m * m) r (fun a b c => intToR (R := F) (matMulTensor m a b c)) → 5 * m * m - 6 * m ≤ 2 * r) ∧ (∀ (m : Nat), 6 ≤ m → 2 * (2 * m * m - 1) < 5 * m * m - 6 * m) ∧ (∀ (F : Type) [SimpleField F] (k : Nat), HasTensorRankAtMost (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) (7 ^ k) (fun a b c => intToR (R := F) (matMulTensor (2 ^ k) a b c)) ∧ ∀ r : Nat, HasTensorRankAtMost (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) (2 ^ k * 2 ^ k) r (fun a b c => intToR (R := F) (matMulTensor (2 ^ k) a b c)) → 5 * 4 ^ k - 6 * 2 ^ k ≤ 2 * r)
def AllTriadFrontierTheorems : Prop := T1a_KoszulVeroneseRankIdentity ∧ T1b_UniversalKoszulDominationOverLFSR ∧ T1c_ByzantineRobustCapacityAndF11Certificate ∧ T1d_FlagPrivacyAndFeasibilityDimensions ∧ T1e_UnconditionedShannonIngletonBarrier ∧ T1f_ProjectiveP3LinearImpossibility ∧ T1g_ZhangYeungReductionAndMFileKoszul ∧ T1h_InfiniteNonShannonConeAndContraction ∧ T1i_Total4VarEntropicAnd5ObjLinearBarrier ∧ T1j_Total6ObjF2EntropicRealizabilityBarrier ∧ T1k_LinearRankSoundnessAndPIRProtocol ∧ T1l_F101CertifiedPIRExistence ∧ T2a_DeterminantIdealSecretIndependence ∧ T2b_ChenStep9AntiPeriodicDFTCancellation ∧ T2c_MLKEMCBDRenyiCliff ∧ T2d_QGTLShiftedLWEBerryCurvature ∧ T2e_Dyadic256RenyiFloorAndQGTLPSD ∧ T2f_UniversalTwistedDFTSelectionRule ∧ T2g_QGTLRenyiVariationalBridgeAndDyadic512 ∧ T2h_AllOrderRenyiHolderTVAndDyadic1024 ∧ T2i_BaiEngineDPITensorizationAndDyadic16384 ∧ T3a_AlgebrizationMultilinearExtensionUniqueness ∧ T3b_LWEToNaturalProofsObstruction ∧ T3c_KatzTrevisanByzantinePIRToLDC ∧ T3d_MLWESingleServerPIRNoiseCeiling ∧ T3e_KoszulFlatteningTensorRankBridge ∧ T3f_ShannonCountingAndLDCSmoothness ∧ T3g_AllMKoszulMatMulLowerBound ∧ T3h_StrassenWinogradExactRankSeven ∧ T3i_BrockettDobkinRectangularAndQuadraticMatMulBound ∧ T3j_ShannonCapacityLovaszC5AndHaemers ∧ T3k_SchwartzZippelAndStrassenSandwich ∧ T3l_InfinitePaleyConferenceShannonCapacity ∧ T3m_BlaserFiveHalvesMatMulBound
end
end TriadFrontier.Challenge
namespace TriadFrontier.Palomar
open TriadFrontier.Challenge
public theorem t1a_koszul_veronese_rank_identity : T1a_KoszulVeroneseRankIdentity := by sorry
public theorem t1b_universal_koszul_domination_over_lfsr : T1b_UniversalKoszulDominationOverLFSR := by sorry
public theorem t1c_byzantine_robust_capacity_and_f11_certificate : T1c_ByzantineRobustCapacityAndF11Certificate := by sorry
public theorem t1d_flag_privacy_and_feasibility_dimensions : T1d_FlagPrivacyAndFeasibilityDimensions := by sorry
public theorem t1e_unconditioned_shannon_ingleton_barrier : T1e_UnconditionedShannonIngletonBarrier := by sorry
public theorem t1f_projective_p3_linear_impossibility : T1f_ProjectiveP3LinearImpossibility := by sorry
public theorem t1g_zhang_yeung_reduction_and_mfile_koszul : T1g_ZhangYeungReductionAndMFileKoszul := by sorry
public theorem t1h_infinite_nonshannon_cone_barrier_and_contraction : T1h_InfiniteNonShannonConeAndContraction := by sorry
public theorem t1i_total_4var_entropic_and_5obj_linear_barrier : T1i_Total4VarEntropicAnd5ObjLinearBarrier := by sorry
public theorem t1j_total_6obj_f2_entropic_realizability_barrier : T1j_Total6ObjF2EntropicRealizabilityBarrier := by sorry
public theorem t1k_linear_rank_soundness_and_pir_protocol : T1k_LinearRankSoundnessAndPIRProtocol := by sorry
public theorem t1l_f101_certified_pir_existence : T1l_F101CertifiedPIRExistence := by sorry
public theorem t2a_determinant_ideal_secret_independence : T2a_DeterminantIdealSecretIndependence := by sorry
public theorem t2b_chen_step9_antiperiodic_dft_cancellation : T2b_ChenStep9AntiPeriodicDFTCancellation := by sorry
public theorem t2c_mlkem_cbd_renyi_cliff : T2c_MLKEMCBDRenyiCliff := by sorry
public theorem t2d_qgtl_shifted_lwe_berry_curvature : T2d_QGTLShiftedLWEBerryCurvature := by sorry
public theorem t2e_dyadic256_renyi_floor_and_qgtl_psd : T2e_Dyadic256RenyiFloorAndQGTLPSD := by sorry
public theorem t2f_universal_twisted_dft_selection_rule : T2f_UniversalTwistedDFTSelectionRule := by sorry
public theorem t2g_qgtl_renyi_variational_bridge_and_dyadic512 : T2g_QGTLRenyiVariationalBridgeAndDyadic512 := by sorry
public theorem t2h_all_order_renyi_holder_tv_and_dyadic1024 : T2h_AllOrderRenyiHolderTVAndDyadic1024 := by sorry
public theorem t2i_bai_engine_dpi_tensorization_and_dyadic16384 : T2i_BaiEngineDPITensorizationAndDyadic16384 := by sorry
public theorem t3a_algebrization_multilinear_extension_uniqueness : T3a_AlgebrizationMultilinearExtensionUniqueness := by sorry
public theorem t3b_lwe_to_natural_proofs_obstruction : T3b_LWEToNaturalProofsObstruction := by sorry
public theorem t3c_katz_trevisan_byzantine_pir_ldc_distance : T3c_KatzTrevisanByzantinePIRToLDC := by sorry
public theorem t3d_mlwe_single_server_pir_noise_ceiling : T3d_MLWESingleServerPIRNoiseCeiling := by sorry
public theorem t3e_koszul_flattening_tensor_rank_bridge : T3e_KoszulFlatteningTensorRankBridge := by sorry
public theorem t3f_shannon_counting_and_ldc_smoothness : T3f_ShannonCountingAndLDCSmoothness := by sorry
public theorem t3g_all_m_koszul_matmul_lower_bound : T3g_AllMKoszulMatMulLowerBound := by sorry
public theorem t3h_strassen_winograd_exact_rank_seven : T3h_StrassenWinogradExactRankSeven := by sorry
public theorem t3i_brockett_dobkin_rectangular_and_quadratic_matmul_bound : T3i_BrockettDobkinRectangularAndQuadraticMatMulBound := by sorry
public theorem t3j_shannon_capacity_lovasz_c5_and_haemers : T3j_ShannonCapacityLovaszC5AndHaemers := by sorry
public theorem t3k_schwartz_zippel_and_strassen_sandwich : T3k_SchwartzZippelAndStrassenSandwich := by sorry
public theorem t3l_infinite_paley_conference_shannon_capacity : T3l_InfinitePaleyConferenceShannonCapacity := by sorry
public theorem t3m_blaser_five_halves_matmul_bound : T3m_BlaserFiveHalvesMatMulBound := by sorry
public theorem prove_all_triad_theorems : AllTriadFrontierTheorems := by sorry
end TriadFrontier.Palomar
