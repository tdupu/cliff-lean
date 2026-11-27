import CliffAuto.CasesO4.O4F

/-!
# `cor:O4-F` and the theorem at L6776: the fundamental domain of `PSL₂(𝒪₄)_∞`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`.

* Theorem at L6776 (STATUS: "L6965-theorem"), proof L6779–6790: "The fundamental domain for
  `PSL₂(𝒪₄)_∞` acting on `V₄` is a union of four chambers of the affine reflection group
  `Vec(𝒪₄) ⋊ W(F₄)`, that is, of four of the `1152` congruent simplices into which the mirrors
  of `W(F₄)` cut the 24-cell `C₂₄`. Its volume is `1/576`, which is `1/288` of the volume of
  `C₂₄`."
* `cor:O4-F` (L6818–6823): "Let `σ` be the permutation matrix given by `σ(a,b,c,d) = (a,b,d,c)`.
  Let `τ` be the transformation `τ(a,b,c,d) = (a,b,c,-d)`. The fundamental domain for
  `PSL₂(𝒪₄)_∞` is then `F = L ∪ σ(L) ∪ τ(L) ∪ στ(L)`."
* Also used: `defn:fundamentalDomain` (L5038), `lem:stabilizer-of-infinity`, the unit group
  `𝒪₄^×` (L6677–6690) and the lemma defining `L` (L6807–6816), formalized in `O4F.lean`.

Main declarations:

* (a) `bridge`: `π : u ↦ (x ↦ u x u*)` maps `𝒪₄^×` into `W(F₄)` (`piR_mem_WF4`) with kernel
  `±1` (`piR_eq_one_iff`); `U = π(𝒪₄^×)` has `288` elements (`Uset_ncard`); `W(F₄)` is the
  disjoint union of the cosets `U R_r`, `R = (1, σ, τ, στ)` (`WF4_cover`, `cosets_disjoint`).
* (b) `cor_O4_F`: `interior F` is an open fundamental domain for `Γ_∞` acting on `V₄ ⊗ ℝ`
  (`IsOpenFundamentalDomain`, identity `±1`), and `closure (interior F) = F`
  (`closure_interior_F`).
* (c) `thm_L6776`: `F` is the union of the four chambers `R_r(L)` (distinct elements of
  `W(F₄)`), `vol F = 1/576` and `vol F = vol C₂₄ / 288`.

## Conventions (as in `O4F.lean` and `CasesO5/FdInfOddball.lean`)

* `(-1,-1,-1 / ℚ)` is the concrete model `CliffCases.Cl 3 (fun _ => -1)` (`C111.A`); `x*` is
  `Cl.rev`, `x'` is `Cl.par`, `x̄` is `Cl.conj`. `𝒪₄^×` is `cliffordUnits O4`
  (`defn:CliffordGroup`).
* `V₄ ⊗ ℝ = ℝ⁴` with coordinates `(a,b,c,d)` on `1, i₁, i₂, i₃`; `π_u` is the real matrix
  `piR u` of `x ↦ u x u*` (`C111.piMat`, extended `ℝ`-linearly).
* `Γ_∞` (`gammaInf`) is the set of matrices `τ_w π_u = (u, w u'; 0, u')` with
  `w ∈ Vec(𝒪₄)`, `u ∈ 𝒪₄^×`; `γ = (a, b; 0, d)` acts by `x ↦ a x a* + b a*` (`act`), which for
  `τ_w π_u` is `x ↦ π_u x + w` (`act_tau_piU`). The identity of `PSL₂` is `γ = ±1`
  (`M2.IsPMOne`).

## Divergences

* `Γ_∞` is taken in the `τ_w π_u` form of `lem:stabilizer-of-infinity`, and its action is
  given by the formula `a x a* + b a*` (valid on `Γ_∞`), as in `CasesO5/FdInfOddball.lean`;
  it is not rederived from "`g ∈ SL₂(𝒪₄)`, `g(∞) = ∞`" and the Möbius action.
* "`F` is the fundamental domain" is read as: `interior F` is an open fundamental domain in
  the sense of `IsOpenFundamentalDomain` (`defn:fundamentalDomain`), with `E = V₄ ⊗ ℝ`; and
  `F = closure (interior F)`. The standing assumptions of `defn:fundamentalDomain` ("`E`
  contractible, discrete orbits") are not part of `IsOpenFundamentalDomain` and are not proved.
* "`U` has index `4` in `W(F₄)`": `U` is not packaged as a subgroup. The statement proved is
  the coset decomposition `W(F₄) = ⊔_{r} U R_r` with `R = (1, σ, τ, στ)` (cover and pairwise
  disjointness, `WF4_cover`, `cosets_disjoint`), together with `|U| = 288` and
  `|W(F₄)| = 1152 = 4 |U|`. The printed proof derives this from a `magma` computation; here it
  is a kernel-checked finite computation (below).
* "Union of four chambers of the affine reflection group": the chambers are the sets `w(L)`,
  `w ∈ W(F₄)` (`O4F.chamber`); `F = ⋃_{w ∈ Tfin} w(L)` with `Tfin = {1, σ, τ, στ}` of
  cardinality `4`.
* The printed proof writes the representatives as "the identity, `diag(1,1,1,-1)`, `(3,4)` and
  their product"; the formalization uses `σ = (3,4)`, `τ = diag(1,1,1,-1)` and `στ = σ ∘ τ`
  exactly as in `cor:O4-F`.
* Proof route. Tiling: `cover_L` (`O4F.lean`) writes every point as `w y + λ`, `y ∈ L`; then
  `w = π_u R_r`. Disjointness: a generic point `y` near `d ∈ interior F` (off the null set of
  walls of the four chambers) lies in some `R_r(L°)`, and `disj_L` (`O4F.lean`) applied to
  `R_{r'}ᵀ π_u R_r` gives `w = 0` and `π_u R_r = R_{r'}`, hence `u = ±1`.

## Computations

The `288` classes of `𝒪₄^×/±1`, a representative `m = 4u` of each and the integer matrix
`P = 2π_u`, and the two certificates `cert1` (every unit of `unitN` is `±` a representative)
and `cert2` (every element of `W(F₄)` is `π_u R_r`) were computed by the agent in Python
(exact integer arithmetic, replicating `O4F.enumN`, `O4F.good`, `O4F.piRaw` and `O4F.tuples`),
and are re-checked by the Lean kernel (`decide +kernel`): `Udata_ok`, `Udata_chain`,
`unitN_cert`, `Udata_disj`, `tuples_cert`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated; the data and certificates were computed by the agent
in Python and are re-checked by the Lean kernel. The fidelity of the statements to the
manuscript has NOT been reviewed by a human.
-/

open Matrix MeasureTheory

noncomputable section

namespace CliffAuto.CasesO4.O4FCor

open CliffCases CliffAuto.CasesO4.O4F
open CliffCases.C111 (A O4 O4_isOrder piMat InVecO4 mem_O4_iff G)

/-! ### Codes -/

/-- Decoding `m ∈ {-4, …, 4}⁸` from its base-`9` code. -/
def dec9 (c : ℕ) : Fin 8 → ℤ := fun k => ((c / 9 ^ (7 - k.val) % 9 : ℕ) : ℤ) - 4

/-- Decoding an integer `4 × 4` matrix with entries in `{-2, …, 2}` from its base-`5` code. -/
def dec5 (c : ℕ) : Fin 4 → Fin 4 → ℤ := fun r k =>
  ((c / 5 ^ (15 - (4 * r.val + k.val)) % 5 : ℕ) : ℤ) - 2

/-- Base-`5` code of a row. -/
def encRow (p : Fin 4 → ℤ) : ℤ := (((p 0 + 2) * 5 + (p 1 + 2)) * 5 + (p 2 + 2)) * 5 + (p 3 + 2)

/-- Base-`5` code of a matrix (inverse of `dec5` on the codes used). -/
def enc5 (P : Fin 4 → Fin 4 → ℤ) : ℤ :=
  ((encRow (P 0) * 625 + encRow (P 1)) * 625 + encRow (P 2)) * 625 + encRow (P 3)

/-- The `288` pairs `(code m, code P)`: `m = 4u` for a representative `u` of each class of
`𝒪₄^×/±1`, and `P = 2π_u`, sorted by `code P` (computed in Python, re-checked by the kernel). -/
def Udata : List (ℕ × ℕ) := [
  (21523356, 15239251560), (19397596, 15239264064), (20340920, 15254881512), (20343840, 15254884112),
  (20340924, 15257976552), (20577116, 15258039072), (20343836, 15259539072), (20580036, 15259601552),
  (20580032, 15262694112), (20577120, 15262696512), (21287164, 15278314064), (21520444, 15278326560),
  (20591700, 38151692908), (20462096, 38151822716), (17203944, 38167322956), (16026060, 38167442668),
  (16272284, 38170417916), (17087324, 38170597708), (15094400, 38245417708), (16142680, 38245597916),
  (15211020, 38248572668), (16155664, 38248692956), (21406740, 38264192716), (10774984, 38264322908),
  (20591696, 38639191468), (20458860, 38639324156), (17208500, 38654823916), (16024424, 38654941708),
  (16276836, 38659478956), (17088924, 38659661668), (15092760, 38732916668), (16144000, 38733098956),
  (15212336, 38737636708), (16157260, 38737753916), (21403784, 38753254156), (10777900, 38753386468),
  (20462100, 40589198956), (20329256, 40589316668), (17454720, 40607911468), (16141080, 40608104156),
  (16393460, 40612628908), (17335184, 40612761716), (16260616, 40686066716), (15079820, 40686198908),
  (16273924, 40690724156), (15199356, 40690916468), (11011180, 40709511668), (21403824, 40709628956),
  (20458856, 41076697916), (20329260, 41076817708), (17456360, 41096972908), (16145600, 41097167716),
  (16391856, 41100130468), (17339700, 41100260156), (16262260, 41175130156), (15081096, 41175260468),
  (16275196, 41178222716), (15197756, 41178417908), (11014096, 41198572708), (21406700, 41198692916),
  (18386384, 50354791468), (17205580, 50354974156), (18269760, 50357948908), (17218528, 50358066716),
  (21406736, 50378223916), (12900748, 50378416708), (20355504, 50451661708), (20459180, 50451853916),
  (17322204, 50472011716), (16037724, 50472128908), (16154348, 50475104156), (17101904, 50475286468),
  (18388020, 50842292908), (17206864, 50842472716), (18268448, 50847010468), (17220160, 50847130156),
  (21403788, 50865722956), (12903664, 50865917668), (20355500, 50940722668), (20461776, 50940917956),
  (17326436, 50959510156), (16039004, 50959630468), (16158576, 50964167716), (17100588, 50964347908),
  (17323516, 52795442956), (18400964, 52795572668), (17336788, 52800097916), (18281424, 52800292708),
  (13136944, 52815730468), (21403820, 52815910156), (20459184, 52896980156), (20565452, 52897160468),
  (17443056, 52912597708), (16259340, 52912792916), (16378880, 52917317668), (17217248, 52917447956),
  (17325124, 53284503916), (18399684, 53284636708), (17338096, 53287598956), (18283028, 53287791668),
  (13139860, 53303228908), (21406704, 53303411716), (20461772, 53386041716), (20565456, 53386223908),
  (17441780, 53401661668), (16263536, 53401853956), (16380192, 53404816708), (17221440, 53404948916),
  (21390520, 63989256552), (21393760, 63989259072), (21521720, 64082851560), (10763320, 64083164064),
  (21392160, 64086126312), (10892920, 64086139312), (21392120, 64087689312), (10896160, 64087701312),
  (11025760, 64090664064), (21521760, 64090976560), (10894520, 64184569072), (10894560, 64184571552),
  (21521724, 73754851560), (12889084, 73754914064), (20473760, 73833006312), (20473440, 73833009312),
  (20472124, 73851601512), (11839164, 73851914112), (20475076, 73853164112), (11839484, 73853476512),
  (11837848, 73872069312), (11840800, 73872071312), (10789564, 73950164064), (21522044, 73950226560),
  (21392156, 75708001512), (13018684, 75708014112), (20473764, 75785976552), (20447516, 75786289072),
  (20342560, 75801726312), (11942840, 75801789312), (11969088, 75809539312), (20578720, 75809601312),
  (12074044, 75825039072), (11837884, 75825351552), (21418404, 75903314112), (10893244, 75903326512),
  (21392124, 76684564112), (13021924, 76684576512), (20473436, 76762539072), (20447196, 76762851552),
  (20342200, 76778289312), (11945760, 76778351312), (11972000, 76786101312), (20578432, 76786164312),
  (12076996, 76801601552), (11840764, 76801914072), (21418364, 76879876512), (10895836, 76879889112),
  (13151524, 78637664064), (21521756, 78637726560), (20447192, 78715819312), (20447520, 78715821312),
  (12075356, 78734414112), (20445916, 78734726512), (12075684, 78735976512), (20448796, 78736289112),
  (12076960, 78754881312), (12074080, 78754884312), (21522084, 78832976560), (10999516, 78833039064),
  (13020288, 88403319072), (13020320, 88403321552), (13125280, 88496914064), (21522080, 88497226560),
  (21418368, 88500189312), (13021600, 88500201312), (21418400, 88501751312), (13019008, 88501764312),
  (21522048, 88504726560), (12915328, 88505039064), (21417088, 88598631552), (21419680, 88598634072),
  (17192280, 99182941708), (16144320, 99183073916), (16286864, 99186036668), (17205260, 99186228956),
  (11955784, 99201666716), (11826220, 99201848908), (10907824, 99284478908), (21510380, 99284661716),
  (16157300, 99300098956), (6576744, 99300291668), (16273884, 99303253916), (6589724, 99303386708),
  (17193920, 99670442668), (16142360, 99670572956), (16288500, 99675097708), (17207184, 99675292916),
  (11959060, 99690730156), (11826184, 99690910468), (10907500, 99771980468), (21510096, 99772160156),
  (16155624, 99787597916), (6578060, 99787792708), (16275236, 99792317956), (6591324, 99792447668),
  (17336460, 101623542716), (16129416, 101623722908), (16275524, 101628260156), (17349764, 101628380468),
  (12088624, 101646972668), (11955820, 101647167956), (21510056, 101721972956), (10881580, 101722167668),
  (6694680, 101740760468), (16142720, 101740880156), (6707984, 101745417908), (16262220, 101745597716),
  (17338424, 102112604156), (16131020, 102112786468), (16273596, 102115761716), (17351364, 102115878908),
  (12088660, 102136036708), (11959024, 102136228916), (21510420, 102209473916), (10881256, 102209666708),
  (6696320, 102229823908), (16143960, 102229941716), (6709260, 102232916468), (16260656, 102233099156),
  (13007020, 111389197708), (21510416, 111389317916), (17323484, 111409472716), (7639644, 111409667908),
  (17206896, 111412630156), (7652588, 111412760468), (17310540, 111487630468), (16155984, 111487760156),
  (16168928, 111490722908), (17219840, 111490917716), (11956108, 111511072916), (11852464, 111511192708),
  (13007344, 111878261668), (21510060, 111878378956), (17325156, 111896974156), (7640924, 111897166468),
  (17205548, 111901691716), (7654224, 111901823908), (17311856, 111975128908), (16156940, 111975261716),
  (16170240, 111979786468), (17218848, 111979979156), (11958736, 111998573956), (11852428, 111998691668),
  (21510092, 113834504156), (13033264, 113834636468), (7757580, 113850136708), (17338064, 113850253916),
  (7770848, 113854791668), (17218560, 113854973956), (17324796, 113928228956), (16247676, 113928411668),
  (16260944, 113932948916), (17231828, 113933066708), (12062380, 113948566468), (11956144, 113948699156),
  (21510384, 114323567716), (13033588, 114323697908), (7759184, 114339197668), (17336820, 114339317956),
  (7772160, 114342292708), (17220128, 114342472916), (17323844, 114417292916), (16248956, 114417472708),
  (16261932, 114420447956), (17233104, 114420567668), (12062416, 114436067908), (11958700, 114436197716),
  (21497116, 137309564064), (21523036, 137309576560), (11944120, 137325194112), (11944480, 137325196512),
  (11970364, 137328289072), (11944156, 137328351552), (11970724, 137329851552), (11944444, 137329914072),
  (11970688, 137333006512), (11970400, 137333009112), (21523324, 137348626560), (2391484, 137348639064)
]

/-- For the `k`-th element `n` of `unitN`, `2 j + s`: `mvec n = ± m_j` (sign `-` iff `s = 1`). -/
def cert1 : List ℕ := [
  574, 378, 402, 382, 406, 424, 448, 428, 452, 462, 486, 466, 490, 508, 532, 512, 536, 222, 46, 70, 260, 446, 422, 226,
  286, 236, 238, 310, 230, 396, 372, 334, 92, 116, 232, 394, 370, 256, 282, 250, 254, 306, 258, 502, 478, 274, 556, 562,
  566, 558, 298, 368, 418, 476, 526, 550, 500, 442, 392, 276, 560, 570, 568, 564, 300, 524, 548, 280, 330, 320, 324, 328,
  304, 416, 440, 242, 130, 154, 354, 456, 480, 266, 350, 336, 338, 346, 290, 506, 530, 340, 176, 200, 312, 86, 110, 60,
  36, 114, 90, 40, 64, 54, 30, 138, 162, 410, 434, 78, 386, 38, 426, 450, 62, 362, 102, 140, 400, 42, 470, 494,
  66, 376, 164, 472, 496, 518, 542, 186, 84, 454, 520, 544, 430, 108, 210, 32, 436, 380, 88, 112, 404, 412, 56, 364,
  388, 188, 212, 104, 80, 34, 58, 166, 142, 360, 384, 28, 366, 488, 122, 146, 464, 390, 52, 190, 126, 514, 498, 474,
  538, 150, 214, 522, 546, 468, 492, 136, 460, 168, 540, 516, 192, 484, 160, 82, 408, 172, 534, 510, 196, 432, 106, 414,
  438, 208, 184, 76, 100, 148, 124, 174, 198, 120, 144, 194, 170, 2, 74, 98, 4, 8, 296, 272, 12, 6, 156, 132,
  322, 316, 294, 270, 318, 326, 96, 50, 134, 180, 204, 158, 26, 72, 248, 292, 246, 244, 268, 252, 182, 206, 10, 18,
  302, 278, 16, 14, 48, 24, 20, 216, 228, 288, 264, 224, 218, 68, 152, 178, 94, 118, 202, 128, 44, 356, 308, 344,
  348, 284, 358, 552, 420, 482, 504, 398, 374, 528, 458, 444, 22, 220, 240, 314, 234, 262, 352, 342, 332, 554, 572, 0,
  1, 573, 555, 333, 343, 353, 263, 235, 315, 241, 221, 23, 445, 459, 529, 375, 399, 505, 483, 421, 553, 359, 285, 349,
  345, 309, 357, 45, 129, 203, 119, 95, 179, 153, 69, 219, 225, 265, 289, 229, 217, 21, 25, 49, 15, 17, 279, 303,
  19, 11, 207, 183, 253, 269, 245, 247, 293, 249, 73, 27, 159, 205, 181, 135, 51, 97, 327, 319, 271, 295, 317, 323,
  133, 157, 7, 13, 273, 297, 9, 5, 99, 75, 3, 171, 195, 145, 121, 199, 175, 125, 149, 101, 77, 185, 209, 439,
  415, 107, 433, 197, 511, 535, 173, 409, 83, 161, 485, 193, 517, 541, 169, 461, 137, 493, 469, 547, 523, 215, 151, 539,
  475, 499, 515, 127, 191, 53, 391, 465, 147, 123, 489, 367, 29, 385, 361, 143, 167, 59, 35, 81, 105, 213, 189, 389,
  365, 57, 413, 405, 113, 89, 381, 437, 33, 211, 109, 431, 545, 521, 455, 85, 187, 543, 519, 497, 473, 165, 377, 67,
  495, 471, 43, 401, 141, 103, 363, 63, 451, 427, 39, 387, 79, 435, 411, 163, 139, 31, 55, 65, 41, 91, 115, 37,
  61, 111, 87, 313, 201, 177, 341, 531, 507, 291, 347, 339, 337, 351, 267, 481, 457, 355, 155, 131, 243, 441, 417, 305,
  329, 325, 321, 331, 281, 549, 525, 301, 565, 569, 571, 561, 277, 393, 443, 501, 551, 527, 477, 419, 369, 299, 559, 567,
  563, 557, 275, 479, 503, 259, 307, 255, 251, 283, 257, 371, 395, 233, 117, 93, 335, 373, 397, 231, 311, 239, 237, 287,
  227, 423, 447, 261, 71, 47, 223, 537, 513, 533, 509, 491, 467, 487, 463, 453, 429, 449, 425, 407, 383, 403, 379, 575
]

/-- For the `k`-th tuple of `tuples` (an element of `W(F₄)`), `4 j + r`: it is `π_{u_j} R_r`. -/
def cert2 : List ℕ := [
  1148, 1150, 1146, 1144, 1149, 1151, 1147, 1145, 1110, 1108, 1104, 1106, 1107, 1105, 1109, 1111, 1133, 1135, 1127, 1125, 1132, 1134, 1126, 1124,
  1131, 1129, 1121, 1123, 1122, 1120, 1128, 1130, 1140, 1142, 1114, 1112, 1141, 1143, 1115, 1113, 1138, 1136, 1116, 1118, 1119, 1117, 1137, 1139,
  46, 44, 40, 42, 43, 41, 45, 47, 4, 6, 2, 0, 5, 7, 3, 1, 31, 29, 21, 23, 22, 20, 28, 30,
  25, 27, 19, 17, 24, 26, 18, 16, 34, 32, 12, 14, 15, 13, 33, 35, 36, 38, 10, 8, 37, 39, 11, 9,
  717, 719, 715, 713, 716, 718, 714, 712, 479, 477, 473, 475, 474, 472, 476, 478, 668, 670, 526, 524, 669, 671, 527, 525,
  666, 664, 520, 522, 523, 521, 665, 667, 621, 623, 571, 569, 620, 622, 570, 568, 619, 617, 573, 575, 574, 572, 616, 618,
  679, 677, 673, 675, 674, 672, 676, 678, 437, 439, 435, 433, 436, 438, 434, 432, 630, 628, 484, 486, 487, 485, 629, 631,
  624, 626, 482, 480, 625, 627, 483, 481, 579, 577, 533, 535, 534, 532, 576, 578, 581, 583, 531, 529, 580, 582, 530, 528,
  708, 710, 686, 684, 709, 711, 687, 685, 470, 468, 444, 446, 447, 445, 469, 471, 613, 615, 567, 565, 612, 614, 566, 564,
  591, 589, 541, 543, 542, 540, 588, 590, 652, 654, 502, 500, 653, 655, 503, 501, 646, 644, 508, 510, 511, 509, 645, 647,
  706, 704, 680, 682, 683, 681, 705, 707, 464, 466, 442, 440, 465, 467, 443, 441, 611, 609, 561, 563, 562, 560, 608, 610,
  585, 587, 539, 537, 584, 586, 538, 536, 642, 640, 504, 506, 507, 505, 641, 643, 648, 650, 498, 496, 649, 651, 499, 497,
  701, 703, 691, 689, 700, 702, 690, 688, 459, 457, 453, 455, 454, 452, 456, 458, 660, 662, 514, 512, 661, 663, 515, 513,
  634, 632, 492, 494, 495, 493, 633, 635, 605, 607, 551, 549, 604, 606, 550, 548, 595, 593, 553, 555, 554, 552, 592, 594,
  699, 697, 693, 695, 694, 692, 696, 698, 461, 463, 451, 449, 460, 462, 450, 448, 658, 656, 516, 518, 519, 517, 657, 659,
  636, 638, 490, 488, 637, 639, 491, 489, 599, 597, 557, 559, 558, 556, 596, 598, 601, 603, 547, 545, 600, 602, 546, 544,
  1054, 1052, 1007, 1005, 1053, 1055, 1004, 1006, 999, 997, 1038, 1036, 996, 998, 1037, 1039, 1046, 1044, 991, 989, 1045, 1047, 988, 990,
  908, 910, 909, 911, 759, 757, 758, 756, 901, 903, 900, 902, 766, 764, 767, 765, 892, 894, 893, 895, 751, 749, 750, 748,
  1100, 1102, 1101, 1103, 959, 957, 958, 956, 1085, 1087, 1084, 1086, 950, 948, 951, 949, 1092, 1094, 1093, 1095, 943, 941, 942, 940,
  862, 860, 807, 805, 861, 863, 804, 806, 815, 813, 854, 852, 812, 814, 853, 855, 846, 844, 799, 797, 845, 847, 796, 798,
  1097, 1099, 1096, 1098, 954, 952, 955, 953, 1088, 1090, 1089, 1091, 939, 937, 938, 936, 1081, 1083, 1080, 1082, 946, 944, 947, 945,
  811, 809, 850, 848, 808, 810, 849, 851, 858, 856, 803, 801, 857, 859, 800, 802, 795, 793, 842, 840, 792, 794, 841, 843,
  1003, 1001, 1050, 1048, 1000, 1002, 1049, 1051, 1042, 1040, 987, 985, 1041, 1043, 984, 986, 995, 993, 1034, 1032, 992, 994, 1033, 1035,
  897, 899, 896, 898, 762, 760, 763, 761, 904, 906, 905, 907, 755, 753, 754, 752, 889, 891, 888, 890, 746, 744, 747, 745,
  1076, 1078, 1077, 1079, 927, 925, 926, 924, 1069, 1071, 1068, 1070, 934, 932, 935, 933, 1060, 1062, 1061, 1063, 919, 917, 918, 916,
  838, 836, 791, 789, 837, 839, 788, 790, 783, 781, 822, 820, 780, 782, 821, 823, 830, 828, 775, 773, 829, 831, 772, 774,
  1030, 1028, 975, 973, 1029, 1031, 972, 974, 983, 981, 1022, 1020, 980, 982, 1021, 1023, 1014, 1012, 967, 965, 1013, 1015, 964, 966,
  884, 886, 885, 887, 743, 741, 742, 740, 869, 871, 868, 870, 734, 732, 735, 733, 876, 878, 877, 879, 727, 725, 726, 724,
  979, 977, 1018, 1016, 976, 978, 1017, 1019, 1026, 1024, 971, 969, 1025, 1027, 968, 970, 963, 961, 1010, 1008, 960, 962, 1009, 1011,
  881, 883, 880, 882, 738, 736, 739, 737, 872, 874, 873, 875, 723, 721, 722, 720, 865, 867, 864, 866, 730, 728, 731, 729,
  1065, 1067, 1064, 1066, 930, 928, 931, 929, 1072, 1074, 1073, 1075, 923, 921, 922, 920, 1057, 1059, 1056, 1058, 914, 912, 915, 913,
  787, 785, 834, 832, 784, 786, 833, 835, 826, 824, 771, 769, 825, 827, 768, 770, 779, 777, 818, 816, 776, 778, 817, 819,
  335, 333, 374, 372, 332, 334, 373, 375, 382, 380, 327, 325, 381, 383, 324, 326, 319, 317, 366, 364, 316, 318, 365, 367,
  237, 239, 236, 238, 94, 92, 95, 93, 228, 230, 229, 231, 79, 77, 78, 76, 221, 223, 220, 222, 86, 84, 87, 85,
  421, 423, 420, 422, 286, 284, 287, 285, 428, 430, 429, 431, 279, 277, 278, 276, 413, 415, 412, 414, 270, 268, 271, 269,
  143, 141, 190, 188, 140, 142, 189, 191, 182, 180, 127, 125, 181, 183, 124, 126, 135, 133, 174, 172, 132, 134, 173, 175,
  424, 426, 425, 427, 275, 273, 274, 272, 417, 419, 416, 418, 282, 280, 283, 281, 408, 410, 409, 411, 267, 265, 266, 264,
  186, 184, 139, 137, 185, 187, 136, 138, 131, 129, 170, 168, 128, 130, 169, 171, 178, 176, 123, 121, 177, 179, 120, 122,
  378, 376, 323, 321, 377, 379, 320, 322, 331, 329, 370, 368, 328, 330, 369, 371, 362, 360, 315, 313, 361, 363, 312, 314,
  232, 234, 233, 235, 91, 89, 90, 88, 217, 219, 216, 218, 82, 80, 83, 81, 224, 226, 225, 227, 75, 73, 74, 72,
  405, 407, 404, 406, 262, 260, 263, 261, 396, 398, 397, 399, 247, 245, 246, 244, 389, 391, 388, 390, 254, 252, 255, 253,
  119, 117, 158, 156, 116, 118, 157, 159, 166, 164, 111, 109, 165, 167, 108, 110, 103, 101, 150, 148, 100, 102, 149, 151,
  311, 309, 358, 356, 308, 310, 357, 359, 350, 348, 295, 293, 349, 351, 292, 294, 303, 301, 342, 340, 300, 302, 341, 343,
  205, 207, 204, 206, 70, 68, 71, 69, 212, 214, 213, 215, 63, 61, 62, 60, 197, 199, 196, 198, 54, 52, 55, 53,
  354, 352, 307, 305, 353, 355, 304, 306, 299, 297, 338, 336, 296, 298, 337, 339, 346, 344, 291, 289, 345, 347, 288, 290,
  208, 210, 209, 211, 59, 57, 58, 56, 201, 203, 200, 202, 66, 64, 67, 65, 192, 194, 193, 195, 51, 49, 50, 48,
  400, 402, 401, 403, 259, 257, 258, 256, 385, 387, 384, 386, 250, 248, 251, 249, 392, 394, 393, 395, 243, 241, 242, 240,
  162, 160, 107, 105, 161, 163, 104, 106, 115, 113, 154, 152, 112, 114, 153, 155, 146, 144, 99, 97, 145, 147, 96, 98
]

/-! ### Kernel checks -/

/-- `-m`. -/
def neg8 (m : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => -m k

/-- Main-involution signs on the blades. -/
def parS : Fin 8 → ℤ := ![1, -1, -1, 1, -1, 1, 1, -1]
/-- Main involution, in coordinates. -/
def parv (m : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => parS k * m k

/-- `piRaw m = 32 P`, i.e. `π_{m/4} = P/2`. -/
def piChk (m : Fin 8 → ℤ) (P : Fin 4 → Fin 4 → ℤ) : Bool :=
  all4 fun r => all4 fun c => piRaw m r c == 32 * P r c

/-- Entrywise equality of integer matrices. -/
def matEqB (P Q : Fin 4 → Fin 4 → ℤ) : Bool := all4 fun i => all4 fun j => P i j == Q i j

/-- Integer matrix product. -/
def intMul (P Q : Fin 4 → Fin 4 → ℤ) : Fin 4 → Fin 4 → ℤ := fun i j => sum4 fun k => P i k * Q k j

/-- The checks on one entry of `Udata`. -/
def entryOK (e : ℕ × ℕ) : Bool :=
  goodM (dec9 e.1) && piChk (dec9 e.1) (dec5 e.2) && autB (dec5 e.2) &&
    beq8 (imul (parv (dec9 e.1)) (revv (dec9 e.1))) e16 && enc5 (dec5 e.2) == (e.2 : ℤ)

theorem Udata_ok : Udata.all entryOK = true := by decide +kernel

theorem Udata_chain : List.IsChain (· < ·) (Udata.map Prod.snd) := by decide +kernel

theorem Udata_length : Udata.length = 288 := by decide +kernel

/-- `p a b` along two lists of equal length. -/
def allZip {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && allZip p as bs
  | _, _ => false

theorem allZip_spec {α β : Type} {p : α → β → Bool} :
    ∀ {l₁ : List α} {l₂ : List β}, allZip p l₁ l₂ = true → ∀ a ∈ l₁, ∃ b ∈ l₂, p a b = true
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [allZip] at h
  | _ :: _, [], h => by simp [allZip] at h
  | a :: as, b :: bs, h => by
    simp only [allZip, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., h.1⟩
    · obtain ⟨y, hy, hxy⟩ := allZip_spec h.2 x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- The `m` of the `k`-th entry. -/
def mOf (k : ℕ) : Fin 8 → ℤ := dec9 (Udata.getD k (0, 0)).1
/-- The `P` of the `k`-th entry. -/
def POf (k : ℕ) : Fin 4 → Fin 4 → ℤ := dec5 (Udata.getD k (0, 0)).2

/-- The check of `cert1` on one unit `n`. -/
def unitChk (n : Fin 8 → ℤ) (c : ℕ) : Bool :=
  decide (c / 2 < 288) && beq8 (mvec n) (if c % 2 = 0 then mOf (c / 2) else neg8 (mOf (c / 2)))

theorem unitN_cert : allZip unitChk unitN cert1 = true := by decide +kernel

/-- `2 R_r` for the coset representatives `1, σ, τ, στ`. -/
def I2 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]]
/-- `2 στ`. -/
def ST2 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, -2], ![0, 0, 2, 0]]
/-- `2 R_r`, `R = (1, σ, τ, στ)`. -/
def R2 : Fin 4 → Fin 4 → Fin 4 → ℤ := ![I2, P2, P3, ST2]

/-- The disjointness check on one entry: `π_u R_r = R_{r'}` only for `r = r'` and `u = ±1`. -/
def disjChk (e : ℕ × ℕ) : Bool :=
  all4 fun r => all4 fun r' => !(matEqB (intMul (dec5 e.2) (R2 r)) (fun i j => 2 * R2 r' i j)) ||
    (r == r' && (beq8 (dec9 e.1) (e4 0) || beq8 (dec9 e.1) (neg8 (e4 0))))

theorem Udata_disj : Udata.all disjChk = true := by decide +kernel

/-- `r ↦ r mod 4`. -/
def rIdx (c : ℕ) : Fin 4 := ⟨c % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The check of `cert2` on one element `t` of `W(F₄)`. -/
def coverChk (t : Fin 24 × Fin 24 × Fin 24 × Fin 24) (c : ℕ) : Bool :=
  decide (c / 4 < 288) && matEqB (fun i j => 2 * tupP t i j) (intMul (POf (c / 4)) (R2 (rIdx c)))

theorem tuples_cert : allZip coverChk tuples cert2 = true := by decide +kernel

/-! ### Algebra in integer coordinates -/

theorem neg8_neg8 (m : Fin 8 → ℤ) : neg8 (neg8 m) = m := by funext k; simp [neg8]

theorem imul_neg_left (m n : Fin 8 → ℤ) : imul (neg8 m) n = neg8 (imul m n) := by
  funext k; simp only [imul, sum8, neg8]; ring

theorem imul_neg_right (m n : Fin 8 → ℤ) : imul m (neg8 n) = neg8 (imul m n) := by
  funext k; simp only [imul, sum8, neg8]; ring

theorem imul_neg_neg (m n : Fin 8 → ℤ) : imul (neg8 m) (neg8 n) = imul m n := by
  rw [imul_neg_left, imul_neg_right, neg8_neg8]

theorem revv_neg (m : Fin 8 → ℤ) : revv (neg8 m) = neg8 (revv m) := by
  funext k; simp only [revv, neg8]; ring

theorem parv_neg (m : Fin 8 → ℤ) : parv (neg8 m) = neg8 (parv m) := by
  funext k; simp only [parv, neg8]; ring

theorem piRaw_neg (m : Fin 8 → ℤ) (r c : Fin 4) : piRaw (neg8 m) r c = piRaw m r c := by
  unfold piRaw
  rw [imul_neg_left, revv_neg, imul_neg_neg]

theorem piChk_neg (m : Fin 8 → ℤ) (P : Fin 4 → Fin 4 → ℤ) : piChk (neg8 m) P = piChk m P := by
  simp only [piChk, piRaw_neg]

theorem mk4_neg (m : Fin 8 → ℤ) : mk4 (neg8 m) = -mk4 m := by
  funext k; rw [Cl.neg_apply]; simp only [mk4, neg8, Cl.mk]; push_cast; ring

theorem one_mk4 : (1 : A) = mk4 (e4 0) := by
  funext k; fin_cases k <;> simp [mk4, e4, Cl.mk, one_applyA]

theorem par_mk4 (m : Fin 8 → ℤ) : Cl.par (mk4 m) = mk4 (parv m) := by
  funext k
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := grade_vals
  fin_cases k <;> simp [Cl.par, mk4, Cl.mk, parv, parS, g0, g1, g2, g3, g4, g5, g6, g7] <;> ring

theorem mk_e16 : (Cl.mk fun k => ((e16 k : ℤ) : ℚ) / 16 : A) = 1 := by
  funext k; fin_cases k <;> simp [e16, Cl.mk, one_applyA]

theorem mk4_mul_eq_one {m n : Fin 8 → ℤ} (h : beq8 (imul m n) e16 = true) : mk4 m * mk4 n = 1 := by
  rw [mk4_mul, beq8_iff.1 h, mk_e16]

theorem mem_O4_of_chk {m : Fin 8 → ℤ}
    (h : all8 (fun i => (sum8 fun k => m k * O4Dz k i) % 4 == 0) = true) : mk4 m ∈ O4 := by
  rw [mem_O4_mk4]
  intro i
  have := (all8_iff _).1 h i
  rw [beq_iff_eq] at this
  exact Int.dvd_of_emod_eq_zero this

theorem blade_eq (c : Fin 4) : (Cl.blade (![0, 1, 2, 4] c) : A) = mk4 (e4 (Vi c)) := by
  funext k; fin_cases c <;> fin_cases k <;> simp [Cl.blade, mk4, Cl.mk, e4, Vi]

/-- `u eᵢ u*` in coordinates, for `u = m/4`. -/
theorem sandwich (m : Fin 8 → ℤ) (c : Fin 4) :
    mk4 m * Cl.blade (![0, 1, 2, 4] c) * Cl.rev (mk4 m) =
      (Cl.mk fun k => (imul (imul m (e4 (Vi c))) (revv m) k : ℚ) / 64 : A) := by
  rw [blade_eq, rev_mk4, mk4_mul]
  rw [show mk4 (fun k => revS k * m k) = (Cl.mk fun k => ((revv m k : ℤ) : ℚ) / 4 : A) from rfl,
    mkd_mul]
  norm_num

theorem piMat_mk4 (m : Fin 8 → ℤ) (r c : Fin 4) : piMat (mk4 m) r c = (piRaw m r c : ℚ) / 64 := by
  unfold piMat
  rw [sandwich]
  rfl

theorem isVec_iff (x : A) : Cl.IsVec x ↔ x 3 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by
  constructor
  · intro h
    exact ⟨h 3 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩
  · rintro ⟨h3, h5, h6, h7⟩ k hk
    fin_cases k <;> first | exact h3 | exact h5 | exact h6 | exact h7 | exact absurd hk (by decide)

theorem vec_decomp {v : A} (hv : Cl.IsVec v) :
    v = ∑ c : Fin 4, v (Vi c) • (Cl.blade (![0, 1, 2, 4] c) : A) := by
  obtain ⟨h3, h5, h6, h7⟩ := (isVec_iff v).1 hv
  funext k
  rw [Cl.sum_apply, Fin.sum_univ_four]
  fin_cases k <;> simp [Cl.blade, Vi] <;> assumption

theorem isVec_sum_smul (f : Fin 4 → ℚ) (v : Fin 4 → A) (hv : ∀ c, Cl.IsVec (v c)) :
    Cl.IsVec (∑ c, f c • v c) := by
  intro k hk
  rw [Cl.sum_apply]
  exact Finset.sum_eq_zero fun c _ => by rw [Cl.smul_apply, hv c k hk, mul_zero]

theorem vpres_of {m : Fin 8 → ℤ} (h : vecOK m = true) (v : A) (hv : Cl.IsVec v) :
    Cl.IsVec (mk4 m * v * Cl.rev (mk4 m)) := by
  rw [vec_decomp hv, Cl.mul_sum_smul, Cl.sum_smul_mul]
  refine isVec_sum_smul _ _ fun c => ?_
  rw [sandwich, isVec_iff]
  have := (all4_iff _).1 h c
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨h3, h5⟩, h6⟩, h7⟩ := this
  simp only [Cl.mk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show imul (imul m (e4 (Vi c))) (revv m) 3 = 0 from h3]; simp
  · rw [show imul (imul m (e4 (Vi c))) (revv m) 5 = 0 from h5]; simp
  · rw [show imul (imul m (e4 (Vi c))) (revv m) 6 = 0 from h6]; simp
  · rw [show imul (imul m (e4 (Vi c))) (revv m) 7 = 0 from h7]; simp

/-- The checks `goodM` make `m/4` a Clifford unit of `𝒪₄` with `u ū = 1`. -/
theorem goodM_spec {m : Fin 8 → ℤ} (h : goodM m = true) :
    mk4 m ∈ cliffordUnits O4 ∧ mk4 m * Cl.conj (mk4 m) = 1 := by
  simp only [goodM, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 : mk4 m * Cl.conj (mk4 m) = 1 := by rw [conj_mk4]; exact mk4_mul_eq_one h1
  have e2 : Cl.conj (mk4 m) * mk4 m = 1 := by rw [conj_mk4]; exact mk4_mul_eq_one h2
  have hc : Cl.conj (mk4 m) ∈ O4 := by rw [conj_mk4]; exact mem_O4_of_chk h4
  exact ⟨⟨⟨mem_O4_of_chk h3, _, hc, e1, e2⟩, ⟨1, by rw [e1, one_smul]⟩, vpres_of h5⟩, e1⟩

/-! ### The map `π` -/

/-- `π_u : x ↦ u x u*` on `V₄ ⊗ ℝ`, as a real matrix (`piMat` extended `ℝ`-linearly). -/
def piR (u : A) : M4 := Matrix.of fun r c => (piMat u r c : ℝ)

theorem piR_mk4 {m : Fin 8 → ℤ} {P : Fin 4 → Fin 4 → ℤ} (h : piChk m P = true) :
    piR (mk4 m) = toR P := by
  ext r c
  have h' := (all4_iff _).1 ((all4_iff _).1 h r) c
  rw [beq_iff_eq] at h'
  simp only [piR, toR, of_apply, piMat_mk4, h']
  push_cast; ring

theorem getD_mem {k : ℕ} (hk : k < 288) : Udata.getD k (0, 0) ∈ Udata := by
  rw [List.getD_eq_getElem _ _ (by rw [Udata_length]; exact hk)]
  exact List.getElem_mem _

theorem entry_ok {e : ℕ × ℕ} (he : e ∈ Udata) : entryOK e = true := List.all_eq_true.1 Udata_ok e he

/-- The representative `u_e = m_e/4` of an entry is a Clifford unit, with `π_{u_e} = P_e/2`. -/
theorem rep_facts {e : ℕ × ℕ} (he : e ∈ Udata) :
    mk4 (dec9 e.1) ∈ cliffordUnits O4 ∧ piR (mk4 (dec9 e.1)) = toR (dec5 e.2) ∧
      Cl.par (mk4 (dec9 e.1)) * Cl.rev (mk4 (dec9 e.1)) = 1 ∧ IsAut (toR (dec5 e.2)) := by
  have ok := entry_ok he
  simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hg, hpi⟩, haut⟩, hpr⟩, -⟩ := ok
  refine ⟨(goodM_spec hg).1, piR_mk4 hpi, ?_, isAut_of (autB_spec haut)⟩
  rw [par_mk4, rev_mk4]
  exact mk4_mul_eq_one hpr

/-- Every Clifford unit is `±u_e` for an entry `e` of `Udata`. -/
theorem unit_rep {u : A} (hu : u ∈ cliffordUnits O4) :
    ∃ e ∈ Udata, u = mk4 (dec9 e.1) ∨ u = mk4 (neg8 (dec9 e.1)) := by
  obtain ⟨n, hn, rfl⟩ := cliffordUnit_mem hu
  obtain ⟨c, -, hc⟩ := allZip_spec unitN_cert n hn
  simp only [unitChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlt, hc⟩ := hc
  refine ⟨_, getD_mem hlt, ?_⟩
  split_ifs at hc
  · left; rw [beq8_iff.1 hc]; rfl
  · right; rw [beq8_iff.1 hc]; rfl

theorem unit_facts {u : A} (hu : u ∈ cliffordUnits O4) :
    ∃ e ∈ Udata, piR u = toR (dec5 e.2) ∧ Cl.par u * Cl.rev u = 1 ∧ IsAut (piR u) ∧
      (u = mk4 (dec9 e.1) ∨ u = mk4 (neg8 (dec9 e.1))) := by
  obtain ⟨e, he, hu'⟩ := unit_rep hu
  have ok := entry_ok he
  simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨-, hpi⟩, haut⟩, hpr⟩, -⟩ := ok
  have hpiu : piR u = toR (dec5 e.2) := by
    rcases hu' with rfl | rfl
    · exact piR_mk4 hpi
    · exact piR_mk4 (by rw [piChk_neg]; exact hpi)
  refine ⟨e, he, hpiu, ?_, hpiu ▸ isAut_of (autB_spec haut), hu'⟩
  rcases hu' with rfl | rfl
  · rw [par_mk4, rev_mk4]; exact mk4_mul_eq_one hpr
  · rw [par_mk4, rev_mk4]
    show mk4 (parv _) * mk4 (revv _) = 1
    rw [parv_neg, revv_neg]
    exact mk4_mul_eq_one (by rw [imul_neg_neg]; exact hpr)

/-! ### The coset representatives `1, σ, τ, στ` -/

/-- `σ(a,b,c,d) = (a,b,d,c)` (`cor:O4-F`). -/
def σM : M4 := toR P2
/-- `τ(a,b,c,d) = (a,b,c,-d)` (`cor:O4-F`). -/
def τM : M4 := toR P3
/-- `R = (1, σ, τ, στ)`. -/
def Rr (r : Fin 4) : M4 := toR (R2 r)

theorem σM_apply (x : V) : σM *ᵥ x = ![x 0, x 1, x 3, x 2] := by
  funext i; fin_cases i <;> simp [σM, P2, toR, mulVec, dotProduct, Fin.sum_univ_four]

theorem τM_apply (x : V) : τM *ᵥ x = ![x 0, x 1, x 2, -x 3] := by
  funext i; fin_cases i <;> simp [τM, P3, toR, mulVec, dotProduct, Fin.sum_univ_four]

theorem toR_mul (P Q : Fin 4 → Fin 4 → ℤ) :
    toR P * toR Q = Matrix.of fun i j => (intMul P Q i j : ℝ) / 4 := by
  ext i j
  simp only [toR, mul_apply, of_apply, Fin.sum_univ_four, intMul, sum4]
  push_cast; ring

theorem toR_inj {P Q : Fin 4 → Fin 4 → ℤ} (h : toR P = toR Q) : P = Q := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [toR, of_apply] at this
  exact_mod_cast (by linarith : (P i j : ℝ) = Q i j)

theorem matEqB_iff {P Q : Fin 4 → Fin 4 → ℤ} : matEqB P Q = true ↔ P = Q := by
  simp only [matEqB, all4_iff, beq_iff_eq]
  exact ⟨fun h => funext fun i => funext fun j => h i j, fun h i j => h ▸ rfl⟩

theorem Rr_zero : Rr 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rr, R2, I2, toR]

theorem Rr_one : Rr 1 = σM := rfl

theorem Rr_two : Rr 2 = τM := rfl

theorem Rr_three : Rr 3 = σM * τM := by
  rw [σM, τM, toR_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rr, R2, ST2, toR, intMul, sum4, P2, P3] <;> norm_num

theorem Rr_aut (r : Fin 4) : IsAut (Rr r) :=
  isAut_of (autB_spec (by revert r; decide +kernel))

theorem Rr_inj : Function.Injective Rr := by
  intro a b h
  have h' := toR_inj h
  have key : ∀ a b : Fin 4, R2 a = R2 b → a = b := by decide +kernel
  exact key a b h'

theorem Rr_fix0 (r : Fin 4) (z : V) : (Rr r *ᵥ z) 0 = z 0 := by
  fin_cases r <;> simp [Rr, R2, I2, P2, P3, ST2, toR, mulVec, dotProduct, Fin.sum_univ_four]

/-- `π_u R_r = R_{r'}` forces `r = r'` and `u = ±1`. -/
theorem disj_of {u : A} (hu : u ∈ cliffordUnits O4) {r r' : Fin 4} (h : piR u * Rr r = Rr r') :
    r = r' ∧ (u = 1 ∨ u = -1) := by
  obtain ⟨e, he, hpi, -, -, hu'⟩ := unit_facts hu
  have hd := List.all_eq_true.1 Udata_disj e he
  have hrr := (all4_iff _).1 ((all4_iff _).1 hd r) r'
  have hm : matEqB (intMul (dec5 e.2) (R2 r)) (fun i j => 2 * R2 r' i j) = true := by
    rw [matEqB_iff]
    funext i j
    have := congrFun (congrFun h i) j
    rw [hpi, Rr, Rr, toR_mul] at this
    simp only [of_apply, toR] at this
    exact_mod_cast (by linarith : ((intMul (dec5 e.2) (R2 r) i j : ℤ) : ℝ) = 2 * R2 r' i j)
  rw [hm] at hrr
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    beq8_iff] at hrr
  obtain ⟨rfl, h1 | h1⟩ := hrr
  · refine ⟨rfl, ?_⟩
    rw [h1] at hu'
    rcases hu' with rfl | rfl
    · left; exact one_mk4.symm
    · right; rw [mk4_neg, ← one_mk4]
  · refine ⟨rfl, ?_⟩
    rw [h1] at hu'
    rcases hu' with rfl | rfl
    · right; rw [mk4_neg, ← one_mk4]
    · left; rw [neg8_neg8, ← one_mk4]

/-- Every element of `W(F₄)` is `π_u R_r` for a representative `u = u_e` and some `r`. -/
theorem cover_W {B : M4} (hB : B ∈ WF4) : ∃ e ∈ Udata, ∃ r, B = toR (dec5 e.2) * Rr r := by
  have hB' : B ∈ (Aut : Set M4) := by rw [← WF4_eq_Aut]; exact hB
  rw [Aut_eq_image] at hB'
  obtain ⟨t, ht, rfl⟩ := hB'
  obtain ⟨c, -, hc⟩ := allZip_spec tuples_cert t ht
  simp only [coverChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlt, hc⟩ := hc
  refine ⟨_, getD_mem hlt, rIdx c, ?_⟩
  rw [matEqB_iff] at hc
  rw [Rr, toR_mul]
  ext i j
  have : (2 * tupP t i j : ℤ) = intMul (POf (c / 4)) (R2 (rIdx c)) i j := congrFun (congrFun hc i) j
  simp only [toR, of_apply]
  rw [show intMul (dec5 (Udata.getD (c / 4) (0, 0)).2) (R2 (rIdx c)) i j =
    intMul (POf (c / 4)) (R2 (rIdx c)) i j from rfl, ← this]
  push_cast; ring

/-! ### Target (a): `U = π(𝒪₄^×)` has order `288` and index `4` in `W(F₄)` -/

/-- `U`, the image of `π : u ↦ (x ↦ u x u*)` on the Clifford units of `𝒪₄`. -/
def Uset : Set M4 := piR '' cliffordUnits O4

/-- `π_u ∈ W(F₄)` for every Clifford unit `u` of `𝒪₄`. -/
theorem piR_mem_WF4 {u : A} (hu : u ∈ cliffordUnits O4) : piR u ∈ WF4 := by
  rw [WF4_eq_Aut]
  obtain ⟨e, -, -, -, h, -⟩ := unit_facts hu
  exact h

theorem Uset_subset_WF4 : Uset ⊆ (WF4 : Set M4) := by
  rintro _ ⟨u, hu, rfl⟩; exact piR_mem_WF4 hu

/-- The kernel of `π` on `𝒪₄^×` is `{±1}`. -/
theorem piR_eq_one_iff {u : A} (hu : u ∈ cliffordUnits O4) : piR u = 1 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro h
    exact (disj_of hu (r := 0) (r' := 0) (by rw [Rr_zero, h, mul_one])).2
  · have hI : piChk (e4 0) I2 = true := by decide +kernel
    have hI2 : toR I2 = 1 := by rw [← Rr_zero]; rfl
    rintro (rfl | rfl)
    · rw [one_mk4, piR_mk4 hI, hI2]
    · rw [one_mk4, ← mk4_neg, piR_mk4 (by rw [piChk_neg]; exact hI), hI2]

/-- The list of the elements of `U`. -/
def Ulist : List M4 := Udata.map fun e => toR (dec5 e.2)

theorem mem_Uset_iff {B : M4} : B ∈ Uset ↔ B ∈ Ulist := by
  simp only [Ulist, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨e, he, hpi, -⟩ := unit_facts hu
    exact ⟨e, he, hpi.symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨hu, hpi, -⟩ := rep_facts he
    exact ⟨_, hu, hpi⟩

theorem Ulist_nodup : Ulist.Nodup := by
  have hs : (Udata.map Prod.snd).Nodup := (List.isChain_iff_pairwise.1 Udata_chain).nodup
  have : Ulist = (Udata.map Prod.snd).map fun c => toR (dec5 c) := by
    simp only [Ulist, List.map_map]; rfl
  rw [this]
  refine hs.map_on fun x hx y hy hxy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
  have h1 := entry_ok he
  have h2 := entry_ok he'
  simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at h1 h2
  have := congrArg enc5 (toR_inj hxy)
  rw [h1.2, h2.2] at this
  exact_mod_cast this

/-- `U` as a finset. -/
noncomputable def Ufin : Finset M4 := Ulist.toFinset

theorem mem_Ufin {B : M4} : B ∈ Ufin ↔ B ∈ Uset := by
  rw [Ufin, List.mem_toFinset, mem_Uset_iff]

theorem Ufin_card : Ufin.card = 288 := by
  rw [Ufin, List.toFinset_card_of_nodup Ulist_nodup, Ulist, List.length_map, Udata_length]

/-- **`|U| = |𝒪₄^×/±1| = 288`.** -/
theorem Uset_ncard : Uset.ncard = 288 := by
  have : Uset = (Ufin : Set M4) := by ext B; rw [Finset.mem_coe, mem_Ufin]
  rw [this, Set.ncard_coe_finset, Ufin_card]

theorem Rr_mem_WF4 (r : Fin 4) : Rr r ∈ WF4 := by rw [WF4_eq_Aut]; exact Rr_aut r

/-- Every `w ∈ W(F₄)` is `π_u R_r` with `π_u ∈ U`, `R_r ∈ {1, σ, τ, στ}`. -/
theorem WF4_cover {B : M4} (hB : B ∈ WF4) : ∃ C ∈ Uset, ∃ r, B = C * Rr r := by
  obtain ⟨e, he, r, rfl⟩ := cover_W hB
  exact ⟨_, mem_Uset_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩), r, rfl⟩

theorem image_cosets :
    (Ufin ×ˢ (Finset.univ : Finset (Fin 4))).image (fun p : M4 × Fin 4 => p.1 * Rr p.2) = Wfin := by
  ext B
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, mem_Wfin, mem_Ufin,
    Prod.exists]
  constructor
  · rintro ⟨C, r, hC, rfl⟩
    exact WF4.mul_mem (Uset_subset_WF4 hC) (Rr_mem_WF4 r)
  · intro hB
    obtain ⟨C, hC, r, rfl⟩ := WF4_cover hB
    exact ⟨C, r, hC, rfl⟩

theorem eq_of_card_image {s : Finset (M4 × Fin 4)} (f : M4 × Fin 4 → M4)
    (h : (s.image f).card = s.card) {a b : M4 × Fin 4} (ha : a ∈ s) (hb : b ∈ s)
    (hab : f a = f b) : a = b :=
  Finset.card_image_iff.1 h (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab

theorem card_cosets :
    ((Ufin ×ˢ (Finset.univ : Finset (Fin 4))).image (fun p : M4 × Fin 4 => p.1 * Rr p.2)).card =
      (Ufin ×ˢ (Finset.univ : Finset (Fin 4))).card := by
  rw [image_cosets, Wfin_card, Finset.card_product, Ufin_card, Finset.card_univ, Fintype.card_fin]

-- The defeq checks below unfold the 288-element list behind `Ufin`.
set_option maxRecDepth 100000 in
/-- **The cosets `U R_r` are disjoint**: `[W(F₄) : U] = 4` with representatives `1, σ, τ, στ`. -/
theorem cosets_disjoint {C C' : M4} (hC : C ∈ Uset) (hC' : C' ∈ Uset) {r r' : Fin 4}
    (h : C * Rr r = C' * Rr r') : C = C' ∧ r = r' := by
  have hm : (C, r) ∈ Ufin ×ˢ (Finset.univ : Finset (Fin 4)) := by
    rw [Finset.mem_product]
    exact ⟨mem_Ufin.2 hC, Finset.mem_univ _⟩
  have hm' : (C', r') ∈ Ufin ×ˢ (Finset.univ : Finset (Fin 4)) := by
    rw [Finset.mem_product]
    exact ⟨mem_Ufin.2 hC', Finset.mem_univ _⟩
  have hf : (fun p : M4 × Fin 4 => p.1 * Rr p.2) (C, r) = (fun p : M4 × Fin 4 => p.1 * Rr p.2) (C', r') := by
    simp only; exact h
  have := eq_of_card_image _ card_cosets hm hm' hf
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  exact ⟨h1, h2⟩

/-- **Target (a), bridge.** `π` maps the Clifford units of `𝒪₄` into `W(F₄)` with kernel `±1`;
its image `U` has `288` elements; `W(F₄)` is the disjoint union of the four cosets `U R_r`,
`R = (1, σ, τ, στ)`; so `|W(F₄)| = 4 |U|`. -/
theorem bridge :
    (∀ u ∈ cliffordUnits O4, piR u ∈ WF4) ∧
    (∀ u ∈ cliffordUnits O4, piR u = 1 ↔ u = 1 ∨ u = -1) ∧
    Uset.ncard = 288 ∧
    (∀ B ∈ WF4, ∃ C ∈ Uset, ∃ r, B = C * Rr r) ∧
    (∀ C ∈ Uset, ∀ C' ∈ Uset, ∀ r r', C * Rr r = C' * Rr r' → C = C' ∧ r = r') ∧
    (∀ r, Rr r ∈ WF4) ∧ Rr 0 = 1 ∧ Rr 1 = σM ∧ Rr 2 = τM ∧ Rr 3 = σM * τM ∧
    (WF4 : Set M4).ncard = 4 * Uset.ncard :=
  ⟨fun _ hu => piR_mem_WF4 hu, fun _ hu => piR_eq_one_iff hu, Uset_ncard,
    fun _ hB => WF4_cover hB, fun _ hC _ hC' _ _ h => cosets_disjoint hC hC' h, Rr_mem_WF4,
    Rr_zero, Rr_one, Rr_two, Rr_three, by rw [WF4_ncard, Uset_ncard]⟩

/-! ### The domain `F = L ∪ σ(L) ∪ τ(L) ∪ στ(L)` -/

/-- **`F = L ∪ σ(L) ∪ τ(L) ∪ στ(L)`** (`cor:O4-F`). -/
def F : Set V :=
  Lset ∪ (fun x => σM *ᵥ x) '' Lset ∪ (fun x => τM *ᵥ x) '' Lset ∪
    (fun x => σM *ᵥ (τM *ᵥ x)) '' Lset

theorem mem_F {x : V} : x ∈ F ↔ ∃ r, ∃ z ∈ Lset, x = Rr r *ᵥ z := by
  simp only [F, Set.mem_union, Set.mem_image]
  constructor
  · rintro (((h | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · exact ⟨0, x, h, by rw [Rr_zero, one_mulVec]⟩
    · exact ⟨1, z, hz, rfl⟩
    · exact ⟨2, z, hz, rfl⟩
    · exact ⟨3, z, hz, by rw [Rr_three, mulVec_mulVec]⟩
  · rintro ⟨r, z, hz, rfl⟩
    fin_cases r
    · left; left; left; simpa [Rr_zero] using hz
    · left; left; right; exact ⟨z, hz, rfl⟩
    · left; right; exact ⟨z, hz, rfl⟩
    · right; exact ⟨z, hz, by simp [Rr_three, mulVec_mulVec]⟩

theorem F_eq_iUnion : F = ⋃ r : Fin 4, chamber (Rr r) := by
  ext x
  rw [mem_F, Set.mem_iUnion]
  simp only [chamber, Set.mem_image]
  exact exists_congr fun r => ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩

theorem isClosed_F : IsClosed F := by
  rw [F_eq_iUnion]
  exact isClosed_iUnion_of_finite fun r =>
    (isCompact_Lset.image (Continuous.matrix_mulVec continuous_const continuous_id)).isClosed

theorem F_le {x : V} (hx : x ∈ F) : x 0 ≤ 1 / 2 := by
  obtain ⟨r, z, hz, rfl⟩ := mem_F.1 hx
  rw [Rr_fix0]; exact hz.2.2.2.2.1

theorem interior_F_lt {x : V} (hx : x ∈ interior F) : x 0 < 1 / 2 := by
  obtain ⟨δ, hδ, h⟩ := exists_add_smul_mem hx ![1, 0, 0, 0]
  have := F_le h
  simp at this
  linarith

theorem image_Lstrict_eq (r : Fin 4) :
    (fun x => Rr r *ᵥ x) '' Lstrict = (fun x => (Rr r)ᵀ *ᵥ x) ⁻¹' Lstrict := by
  refine congrFun (Set.image_eq_preimage_of_inverse (f := fun x : V => Rr r *ᵥ x)
    (g := fun x : V => (Rr r)ᵀ *ᵥ x) (fun x => ?_) (fun x => ?_)) Lstrict
  · simp only; rw [mulVec_mulVec, (Rr_aut r).1, one_mulVec]
  · simp only; rw [mulVec_mulVec, (Rr_aut r).mul_tr, one_mulVec]

theorem image_Lstrict_sub (r : Fin 4) : (fun x => Rr r *ᵥ x) '' Lstrict ⊆ interior F := by
  refine interior_maximal ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact mem_F.2 ⟨r, z, Lstrict_subset hz, rfl⟩
  · rw [image_Lstrict_eq]
    exact isOpen_Lstrict.preimage (Continuous.matrix_mulVec continuous_const continuous_id)

theorem F_subset_closure : F ⊆ closure (interior F) := by
  intro x hx
  obtain ⟨r, z, hz, rfl⟩ := mem_F.1 hx
  rw [← closure_Lstrict] at hz
  have h1 := image_closure_subset_closure_image
    (Continuous.matrix_mulVec continuous_const continuous_id : Continuous fun x : V => Rr r *ᵥ x)
    ⟨z, hz, rfl⟩
  exact closure_mono (image_Lstrict_sub r) h1

/-- `F` is the closure of its interior. -/
theorem closure_interior_F : closure (interior F) = F :=
  le_antisymm (closure_minimal interior_subset isClosed_F) F_subset_closure

/-! ### `Γ_∞` and its action -/

/-- The coordinates of `w ∈ V₄` on `1, i₁, i₂, i₃`, as a point of `V₄ ⊗ ℝ`. -/
def ofV (w : A) : V := fun r => (w (Vi r) : ℝ)

/-- `Γ_∞ ⊂ PSL₂(𝒪₄)`, through its representing matrices `τ_w π_u = (u, w u'; 0, u')`,
`w ∈ Vec(𝒪₄)`, `u ∈ 𝒪₄^×` (`lem:stabilizer-of-infinity`, as in `CasesO5/FdInfOddball.lean`). -/
def gammaInf : Set (M2 3 G) :=
  {γ | ∃ u ∈ cliffordUnits O4, ∃ w : A, Cl.IsVec w ∧ w ∈ O4 ∧ γ = M2.tau w * M2.piU u}

/-- The action of `γ = (a, b; 0, d) ∈ Γ_∞` on `V₄ ⊗ ℝ`: `x ↦ (a x + b) d⁻¹ = a x a* + b a*`. -/
def act (γ : M2 3 G) (x : V) : V := piR γ.a *ᵥ x + ofV (γ.b * Cl.rev γ.a)

theorem act_tau_piU {u : A} (hpr : Cl.par u * Cl.rev u = 1) (w : A) (x : V) :
    act (M2.tau w * M2.piU u) x = piR u *ᵥ x + ofV w := by
  have : M2.tau w * M2.piU u = ⟨u, w * Cl.par u, 0, Cl.par u⟩ := by
    show (⟨1 * u + w * 0, 1 * 0 + w * Cl.par u, 0 * u + 1 * 0, 0 * 0 + 1 * Cl.par u⟩ : M2 3 G) = _
    simp only [Cl.one_mul, Cl.mul_zero, Cl.zero_mul, add_zero, zero_add]
  rw [this, act]
  simp only
  rw [← assoc, hpr, Cl.mul_one]

theorem ofV_mem {w : A} (hv : Cl.IsVec w) (hw : w ∈ O4) : ofV w ∈ Λ := by
  obtain ⟨h3, h5, h6, h7⟩ := (isVec_iff w).1 hv
  refine (mem_Λ_iff_vec _).2 ⟨fun r => w (Vi r), ?_, fun i => rfl⟩
  have : (Cl.mk ![w (Vi 0), w (Vi 1), w (Vi 2), 0, w (Vi 3), 0, 0, 0] : A) = w := by
    funext k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · exact h3.symm
    · rfl
    · exact h5.symm
    · exact h6.symm
    · exact h7.symm
  unfold InVecO4
  rw [this]; exact hw

theorem eq_zero_of_ofV {w : A} (hv : Cl.IsVec w) (h : ofV w = 0) : w = 0 := by
  obtain ⟨h3, h5, h6, h7⟩ := (isVec_iff w).1 hv
  have h' : ∀ r, w (Vi r) = 0 := fun r => by
    have := congrFun h r; simp only [ofV, Pi.zero_apply] at this; exact_mod_cast this
  funext k
  fin_cases k
  · exact h' 0
  · exact h' 1
  · exact h' 2
  · exact h3
  · exact h' 3
  · exact h5
  · exact h6
  · exact h7

/-! ### Target (b): `cor:O4-F` -/

theorem tiling (x : V) :
    ∃ γ ∈ gammaInf, ∃ y ∈ closure (interior F) ∩ Set.univ, act γ y = x := by
  obtain ⟨B, hB, l, hl, y, hy, rfl⟩ := cover_L x
  obtain ⟨e, he, r, rfl⟩ := cover_W hB
  obtain ⟨hu, hpi, hpr, -⟩ := rep_facts he
  obtain ⟨v, hv, hlv⟩ := (mem_Λ_iff_vec l).1 hl
  set w : A := Cl.mk ![v 0, v 1, v 2, 0, v 3, 0, 0, 0] with hw
  have hwv : Cl.IsVec w := (isVec_iff w).2 ⟨rfl, rfl, rfl, rfl⟩
  have hofV : ofV w = l := by
    funext i; fin_cases i <;> simp [ofV, hw, Vi, Cl.mk, hlv]
  refine ⟨M2.tau w * M2.piU (mk4 (dec9 e.1)), ⟨_, hu, w, hwv, hv, rfl⟩, Rr r *ᵥ y,
    ⟨F_subset_closure (mem_F.2 ⟨r, y, hy, rfl⟩), trivial⟩, ?_⟩
  rw [act_tau_piU hpr, mulVec_mulVec, hpi, hofV]

theorem volume_image_walls (r : Fin 4) : volume ((fun x => Rr r *ᵥ x) '' walls) = 0 := by
  rw [show (fun x => Rr r *ᵥ x) '' walls = Matrix.toLin' (Rr r) '' walls from rfl,
    Measure.addHaar_image_linearMap, volume_walls, mul_zero]

theorem disjoint {γ : M2 3 G} (hγ : γ ∈ gammaInf) {d : V} (hd : d ∈ interior F)
    (hγd : act γ d ∈ interior F) : M2.IsPMOne γ := by
  obtain ⟨u, hu, w, hwv, hwO, rfl⟩ := hγ
  obtain ⟨e, he, hpi, hpr, haut, -⟩ := unit_facts hu
  have hact : ∀ z, act (M2.tau w * M2.piU u) z = piR u *ᵥ z + ofV w := fun z =>
    act_tau_piU hpr w z
  rw [hact] at hγd
  have hgc : Continuous fun z : V => piR u *ᵥ z + ofV w :=
    (Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const
  set S := interior F ∩ (fun z : V => piR u *ᵥ z + ofV w) ⁻¹' interior F with hSdef
  have hS : IsOpen S := isOpen_interior.inter (isOpen_interior.preimage hgc)
  have hdS : d ∈ S := ⟨hd, hγd⟩
  set Bad := ⋃ r : Fin 4, (fun x => Rr r *ᵥ x) '' walls with hBad
  have hB : volume Bad = 0 := measure_iUnion_null fun r => volume_image_walls r
  obtain ⟨y, hyS, hyB⟩ : ∃ y ∈ S, y ∉ Bad := by
    by_contra hc
    push Not at hc
    have h1 := hS.measure_pos volume ⟨d, hdS⟩
    have h2 : volume S ≤ volume Bad := measure_mono hc
    rw [hB] at h2
    exact absurd h1 (not_lt.2 h2)
  obtain ⟨r, z, hz, rfl⟩ := mem_F.1 (interior_subset hyS.1)
  have hzw : z ∉ walls := fun h => hyB (Set.mem_iUnion.2 ⟨r, z, h, rfl⟩)
  have hzs : z ∈ Lstrict := by
    have h1 := isDomS_of_not_walls hz hzw
    have h2 := interior_F_lt hyS.1
    rw [Rr_fix0] at h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
  obtain ⟨r', z', hz', hgz⟩ := mem_F.1 (interior_subset hyS.2)
  simp only at hgz
  have hR' := Rr_aut r'
  have key : ((Rr r')ᵀ * piR u * Rr r) *ᵥ z + (Rr r')ᵀ *ᵥ ofV w ∈ Lset := by
    have : (Rr r')ᵀ *ᵥ (piR u *ᵥ (Rr r *ᵥ z) + ofV w) = z' := by
      rw [hgz, mulVec_mulVec, hR'.1, one_mulVec]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec] at this
    rw [this]; exact hz'
  have hA : IsAut ((Rr r')ᵀ * piR u * Rr r) := (hR'.tr.mul haut).mul (Rr_aut r)
  have hl : (Rr r')ᵀ *ᵥ ofV w ∈ Λ := (hR'.tr.2 _).1 (ofV_mem hwv hwO)
  obtain ⟨h1, h0⟩ := disj_L hA hl hzs key
  have hw0 : ofV w = 0 := by
    have := congrArg (fun v => Rr r' *ᵥ v) h0
    simp only [mulVec_mulVec, hR'.mul_tr, one_mulVec, mulVec_zero] at this
    exact this
  have hw : w = 0 := eq_zero_of_ofV hwv hw0
  have hpu : piR u * Rr r = Rr r' := by
    have := congrArg (fun M => Rr r' * M) h1
    simp only [mul_one] at this
    rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR'.mul_tr, Matrix.one_mul]
  obtain ⟨-, hu1 | hu1⟩ := disj_of hu hpu
  · subst hu1; subst hw; decide +kernel
  · subst hu1; subst hw; decide +kernel

/-- **`cor:O4-F`** (auto tex L6818–6823): with `σ(a,b,c,d) = (a,b,d,c)` and
`τ(a,b,c,d) = (a,b,c,-d)`, `F = L ∪ σ(L) ∪ τ(L) ∪ στ(L)` is a fundamental domain for
`PSL₂(𝒪₄)_∞` acting on `V₄ ⊗ ℝ`: its interior is an open fundamental domain
(`defn:fundamentalDomain`, L5038) for `Γ_∞ = {τ_w π_u}` acting by `x ↦ u x u* + w`, with
identity `±1`; and `F` is the closure of its interior (`closure_interior_F`). -/
theorem cor_O4_F :
    CliffAuto.Domains.FundamentalDomain.IsOpenFundamentalDomain (Set.univ : Set V)
      gammaInf act M2.IsPMOne (interior F) :=
  ⟨isOpen_interior, Set.subset_univ _, fun _ _ _ _ => trivial, fun x _ => tiling x,
    fun _ hγ _ hd h => disjoint hγ hd h⟩

/-! ### Target (c): the theorem at L6776 -/

/-- The four chambers `R_r(L)`, `R = (1, σ, τ, στ)`. -/
noncomputable def Tfin : Finset M4 := Finset.univ.image Rr

theorem Tfin_card : Tfin.card = 4 := by
  rw [Tfin, Finset.card_image_of_injective _ Rr_inj, Finset.card_univ, Fintype.card_fin]

theorem F_eq_biUnion : F = ⋃ B ∈ Tfin, chamber B := by
  rw [F_eq_iUnion]
  ext x
  simp [Tfin]

theorem volume_F : volume F = 1 / 576 := by
  rw [F_eq_biUnion, volume_biUnion_chamber _ fun B hB => ?_, Tfin_card, volume_Lset]
  · rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
    rw [show (2304 : ENNReal) = 4 * 576 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hB
    exact Rr_aut r

/-- **Theorem at auto tex L6776** ("L6965-theorem"): the fundamental domain `F` of
`PSL₂(𝒪₄)_∞` is the union of four chambers `w(L)`, `w ∈ W(F₄)`, of the affine reflection group
`Vec(𝒪₄) ⋊ W(F₄)`; its volume is `1/576`, which is `1/288` of the volume of `C₂₄`. -/
theorem thm_L6776 :
    F = ⋃ B ∈ Tfin, chamber B ∧ Tfin.card = 4 ∧ (∀ B ∈ Tfin, B ∈ WF4) ∧
      volume F = 1 / 576 ∧ volume F = volume C24 / 288 := by
  refine ⟨F_eq_biUnion, Tfin_card, fun B hB => ?_, volume_F, ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hB
    exact Rr_mem_WF4 r
  · rw [volume_F, volume_C24, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      mul_one, mul_one, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num


end CliffAuto.CasesO4.O4FCor
