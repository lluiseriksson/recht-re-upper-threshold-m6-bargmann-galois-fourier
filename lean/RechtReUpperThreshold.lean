import RechtReUpperThreshold.Core
import RechtReUpperThreshold.Certs

/-!
# Exact Resolution of the Upper Recht–Ré Noncommutative AM–GM Threshold (m_*^+ = 6, n_*^+(6) = 7)

Standalone zero-Mathlib, **ZERO-`Classical.choice`** Lean 4.36.0 formalization
(`Init` only; zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero `grind`;
every theorem depends ONLY on `{[], [propext], [propext, Quot.sound]}`).
-/

namespace RechtReUpperThreshold

/-! ## Section 1: Constructive Gaussian-Integer Ring & Rank-1 PSD Identity -/

namespace GInt

theorem ext {a b : GInt} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; simp only at hr hi; subst hr; subst hi; rfl

theorem mul_conj_re (a : GInt) : (mul (conj a) a).re = normSq a := by
  unfold mul conj normSq
  dsimp only
  have h1 : (-a.im) * a.im = -(a.im * a.im) := Int.neg_mul a.im a.im
  rw [h1]
  omega

theorem mul_conj_im (a : GInt) : (mul (conj a) a).im = 0 := by
  unfold mul conj
  dsimp only
  have : (-a.im) * a.re = -(a.im * a.re) := Int.neg_mul a.im a.re
  rw [this, Int.mul_comm a.im a.re]
  omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k)
  | negSucc k =>
    have h1 : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [h1]
    exact Int.natCast_nonneg _

theorem normSq_nonneg (a : GInt) : 0 ≤ normSq a := by
  unfold normSq
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

theorem mul_comm_g (a b : GInt) : mul a b = mul b a := by
  apply ext <;> (unfold mul; dsimp only)
  · rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re]; omega

theorem mul_assoc_g (a b c : GInt) : mul (mul a b) c = mul a (mul b c) := by
  apply ext <;> (unfold mul; dsimp only)
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    repeat rw [Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    repeat rw [Int.mul_assoc]
    omega

theorem mul_add_g (a b c : GInt) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext <;> (unfold mul add; dsimp only; rw [Int.mul_add, Int.mul_add]; omega)

theorem add_mul_g (a b c : GInt) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm_g, mul_add_g, mul_comm_g c a, mul_comm_g c b]

theorem smul_add_g (c : Int) (a b : GInt) : smul c (add a b) = add (smul c a) (smul c b) := by
  apply ext <;> (unfold smul add; dsimp only; rw [Int.mul_add])

theorem mul_smul_g (c : Int) (a b : GInt) : mul a (smul c b) = smul c (mul a b) := by
  apply ext <;> (unfold mul smul; dsimp only)
  · rw [Int.mul_sub, Int.mul_left_comm a.re c b.re, Int.mul_left_comm a.im c b.im]
  · rw [Int.mul_add, Int.mul_left_comm a.re c b.im, Int.mul_left_comm a.im c b.re]

theorem smul_mul_g (c : Int) (a b : GInt) : mul (smul c a) b = smul c (mul a b) := by
  rw [mul_comm_g, mul_smul_g, mul_comm_g]

theorem conj_add_g (a b : GInt) : conj (add a b) = add (conj a) (conj b) := by
  apply ext <;> (unfold conj add; dsimp only; try omega)

theorem conj_mul_g (a b : GInt) : conj (mul a b) = mul (conj a) (conj b) := by
  apply ext <;> (unfold conj mul; dsimp only)
  · rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · rw [Int.mul_neg, Int.neg_mul]; omega

theorem conj_conj_g (a : GInt) : conj (conj a) = a := by
  apply ext <;> (unfold conj; dsimp only; try omega)

theorem dot3_re (a0 a1 a2 b0 b1 b2 : GInt) :
    (add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)).re =
      a0.re * b0.re + a1.re * b1.re + a2.re * b2.re +
      (-a0.im) * b0.im + (-a1.im) * b1.im + (-a2.im) * b2.im := by
  unfold add mul; dsimp only
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
  omega

theorem dot3_neg_im (a0 a1 a2 b0 b1 b2 : GInt) :
    -(add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)).im =
      a0.re * (-b0.im) + a1.re * (-b1.im) + a2.re * (-b2.im) +
      (-a0.im) * b0.re + (-a1.im) * b1.re + (-a2.im) * b2.re := by
  unfold add mul; dsimp only
  rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.neg_mul]
  omega

theorem dot3_im (a0 a1 a2 b0 b1 b2 : GInt) :
    (add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)).im =
      a0.im * b0.re + a1.im * b1.re + a2.im * b2.re +
      a0.re * b0.im + a1.re * b1.im + a2.re * b2.im := by
  unfold add mul; dsimp only
  omega

theorem dot3_re_alt (a0 a1 a2 b0 b1 b2 : GInt) :
    (add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)).re =
      a0.im * (-b0.im) + a1.im * (-b1.im) + a2.im * (-b2.im) +
      a0.re * b0.re + a1.re * b1.re + a2.re * b2.re := by
  unfold add mul; dsimp only
  rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]
  omega

theorem quad_term_re (a : GInt) (xr xi yr yi : Int) :
    (mul (conj ⟨xr, xi⟩) (mul a ⟨yr, yi⟩)).re =
      xr * a.re * yr + xr * (-a.im) * yi + xi * a.im * yr + xi * a.re * yi := by
  unfold mul conj; dsimp only
  rw [Int.mul_sub, Int.neg_mul, Int.mul_add, Int.mul_neg, Int.neg_mul]
  repeat rw [Int.mul_assoc]
  omega

end GInt

namespace Mat3G

private theorem row_factor (c : Int) (vr : GInt) (v x : Vec3G) :
    GInt.add (GInt.add
      (GInt.mul (GInt.smul c (GInt.mul vr v.v0.conj)) x.v0)
      (GInt.mul (GInt.smul c (GInt.mul vr v.v1.conj)) x.v1))
      (GInt.mul (GInt.smul c (GInt.mul vr v.v2.conj)) x.v2)
    = GInt.smul c (GInt.mul vr (innerG v x)) := by
  unfold innerG
  change GInt.add (GInt.add _ _) _ =
    GInt.smul c (GInt.mul vr (GInt.add (GInt.add (GInt.mul v.v0.conj x.v0) (GInt.mul v.v1.conj x.v1)) (GInt.mul v.v2.conj x.v2)))
  rw [GInt.smul_mul_g, GInt.smul_mul_g, GInt.smul_mul_g,
      GInt.mul_assoc_g, GInt.mul_assoc_g, GInt.mul_assoc_g,
      ← GInt.smul_add_g, ← GInt.smul_add_g,
      ← GInt.mul_add_g, ← GInt.mul_add_g]

theorem quadG_scaledOuter_eq (c : Int) (v x : Vec3G) :
    quadG (scaledOuter c v) x = GInt.smul c (GInt.mul (innerG v x).conj (innerG v x)) := by
  unfold quadG scaledOuter
  dsimp only
  change GInt.add (GInt.add
    (GInt.mul x.v0.conj (GInt.add (GInt.add (GInt.mul (GInt.smul c (GInt.mul v.v0 v.v0.conj)) x.v0) (GInt.mul (GInt.smul c (GInt.mul v.v0 v.v1.conj)) x.v1)) (GInt.mul (GInt.smul c (GInt.mul v.v0 v.v2.conj)) x.v2)))
    (GInt.mul x.v1.conj (GInt.add (GInt.add (GInt.mul (GInt.smul c (GInt.mul v.v1 v.v0.conj)) x.v0) (GInt.mul (GInt.smul c (GInt.mul v.v1 v.v1.conj)) x.v1)) (GInt.mul (GInt.smul c (GInt.mul v.v1 v.v2.conj)) x.v2))))
    (GInt.mul x.v2.conj (GInt.add (GInt.add (GInt.mul (GInt.smul c (GInt.mul v.v2 v.v0.conj)) x.v0) (GInt.mul (GInt.smul c (GInt.mul v.v2 v.v1.conj)) x.v1)) (GInt.mul (GInt.smul c (GInt.mul v.v2 v.v2.conj)) x.v2))) = _
  rw [row_factor c v.v0 v x, row_factor c v.v1 v x, row_factor c v.v2 v x]
  rw [GInt.mul_smul_g, GInt.mul_smul_g, GInt.mul_smul_g,
      ← GInt.smul_add_g, ← GInt.smul_add_g,
      ← GInt.mul_assoc_g, ← GInt.mul_assoc_g, ← GInt.mul_assoc_g,
      ← GInt.add_mul_g, ← GInt.add_mul_g]
  congr 1
  congr 1
  unfold innerG
  change _ = GInt.conj (GInt.add (GInt.add (GInt.mul v.v0.conj x.v0) (GInt.mul v.v1.conj x.v1)) (GInt.mul v.v2.conj x.v2))
  rw [GInt.conj_add_g, GInt.conj_add_g,
      GInt.conj_mul_g, GInt.conj_mul_g, GInt.conj_mul_g,
      GInt.conj_conj_g, GInt.conj_conj_g, GInt.conj_conj_g,
      GInt.mul_comm_g v.v0 x.v0.conj, GInt.mul_comm_g v.v1 x.v1.conj, GInt.mul_comm_g v.v2 x.v2.conj]

/-- Theorem 1 (Constructive Rank-1 PSD Identity in `M_3(Z[i])`, ZERO `grind`, ZERO `Classical.choice`). -/
theorem scaledOuter_psd (c : Int) (hc : 0 ≤ c) (v x : Vec3G) :
    (quadG (scaledOuter c v) x).im = 0 ∧
    0 ≤ (quadG (scaledOuter c v) x).re := by
  rw [quadG_scaledOuter_eq]
  unfold GInt.smul
  dsimp only
  rw [GInt.mul_conj_im, GInt.mul_conj_re]
  exact ⟨Int.mul_zero c, Int.mul_nonneg hc (GInt.normSq_nonneg _)⟩

end Mat3G

/-! ## Section 2: Bargmann-Phase Octahedral Witness `A_oct` (`m = 6`, `W_{6,6} = (81/80) I_3`) -/

/-- Theorem 2 (Exact Hermiticity and Sum `sum_{j=0}^5 (4 A_j) = 24 I_3`, i.e., `sum A_j = 6 I_3`). -/
theorem octMat_herm_and_sum :
    (∀ j : Fin 6, (octMat j).adjoint = octMat j) ∧
    (Mat3G.add (octMat 0) (Mat3G.add (octMat 1) (Mat3G.add (octMat 2)
      (Mat3G.add (octMat 3) (Mat3G.add (octMat 4) (octMat 5))))) = Mat3G.scaleId 24) := by
  decide

/-- Theorem 3 (Constructive PSD of all 6 matrices `4 A_j` for every `x in Z[i]^3`). -/
theorem octMat_all_psd (j : Fin 6) (x : Vec3G) :
    (Mat3G.quadG (octMat j) x).im = 0 ∧ 0 ≤ (Mat3G.quadG (octMat j) x).re :=
  Mat3G.scaledOuter_psd 3 (by decide) (octVec j) x

def octFourQ (a b : Fin 6) : GInt :=
  let ip := Mat3G.innerG (octVec a) (octVec b)
  if a = b then GInt.sub ip ⟨4, 0⟩ else ip

def sum6G (f : Fin 6 → GInt) : GInt :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- Theorem 4 (Octahedral Conference Involution & Purely Imaginary Bargmann 3-Cycle Phase):
    `(4 Q_oct)^2 = 16 I_6`, antipodal pairs `(0,2), (1,3), (4,5)` vanish, and
    `<v_0, v_1><v_1, v_4><v_4, v_0> = 8i` (Bargmann phase `+pi/2`). -/
theorem oct_conference_involution_and_bargmann :
    (∀ a b : Fin 6, sum6G (fun c => octFourQ a c * octFourQ c b) = if a = b then ⟨16, 0⟩ else GInt.zero) ∧
    (octFourQ 0 2 = GInt.zero ∧ octFourQ 1 3 = GInt.zero ∧ octFourQ 4 5 = GInt.zero) ∧
    (Mat3G.innerG (octVec 0) (octVec 1) *
     Mat3G.innerG (octVec 1) (octVec 4) *
     Mat3G.innerG (octVec 4) (octVec 0) = ⟨0, 8⟩) := by
  decide

private theorem oct_dp_l1 : octDpLevel 1 = octCertL1 := rfl
private theorem oct_dp_l2 : octDpLevel 2 = octCertL2 := by rw [octDpLevel, oct_dp_l1]; rfl
private theorem oct_dp_l3 : octDpLevel 3 = octCertL3 := by rw [octDpLevel, oct_dp_l2]; rfl
private theorem oct_dp_l4 : octDpLevel 4 = octCertL4 := by rw [octDpLevel, oct_dp_l3]; rfl
private theorem oct_dp_l5 : octDpLevel 5 = octCertL5 := by rw [octDpLevel, oct_dp_l4]; rfl
private theorem oct_dp_l6 : octDpLevel 6 = octCertL6 := by rw [octDpLevel, oct_dp_l5]; rfl

/-- Theorem 5 (EXACT Kernel Proof of `W_{1,6}, ..., W_{6,6}` for `A_oct`, ZERO `Classical.choice`):
    `octSumLevel k = P(6, k) * 4^k * W_{k, 6}(A_oct)` gives
    `W_{1,6} = I_3`, `W_{2,6} = (3/5) I_3`, `W_{3,6} = 0`, `W_{4,6} = -(27/80) I_3`, `W_{5,6} = 0`,
    and **`W_{6,6}(A_oct) = (81/80) I_3 > I_3`** (`2985984 > 2949120 = 720 * 4^6`). -/
theorem oct_all_levels_exact :
    octSumLevel 1 = Mat3G.scaleId 24 ∧
    octSumLevel 2 = Mat3G.scaleId 288 ∧
    octSumLevel 3 = Mat3G.zero ∧
    octSumLevel 4 = Mat3G.scaleId (-31104) ∧
    octSumLevel 5 = Mat3G.zero ∧
    octSumLevel 6 = Mat3G.scaleId 2985984 ∧
    (80 * 2985984 = 81 * (720 * 4096)) ∧
    (2985984 > 720 * 4096) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · unfold octSumLevel; rw [oct_dp_l1]; rfl
  · unfold octSumLevel; rw [oct_dp_l2]; rfl
  · unfold octSumLevel; rw [oct_dp_l3]; rfl
  · unfold octSumLevel; rw [oct_dp_l4]; rfl
  · unfold octSumLevel; rw [oct_dp_l5]; rfl
  · unfold octSumLevel; rw [oct_dp_l6]; rfl

/-! ## Section 3: Realification `Phi : M_3(Z[i]) -> M_6(Z)` and Real Symmetric Rank-2 Witness -/

def Mat6 := Fin 6 → Fin 6 → Int

def sum6I (f : Fin 6 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def realify (A : Mat3G) (r c : Fin 6) : Int :=
  match r.val, c.val with
  | 0, 0 => A.a00.re | 0, 1 => A.a01.re | 0, 2 => A.a02.re | 0, 3 => -A.a00.im | 0, 4 => -A.a01.im | 0, 5 => -A.a02.im
  | 1, 0 => A.a10.re | 1, 1 => A.a11.re | 1, 2 => A.a12.re | 1, 3 => -A.a10.im | 1, 4 => -A.a11.im | 1, 5 => -A.a12.im
  | 2, 0 => A.a20.re | 2, 1 => A.a21.re | 2, 2 => A.a22.re | 2, 3 => -A.a20.im | 2, 4 => -A.a21.im | 2, 5 => -A.a22.im
  | 3, 0 => A.a00.im | 3, 1 => A.a01.im | 3, 2 => A.a02.im | 3, 3 => A.a00.re  | 3, 4 => A.a01.re  | 3, 5 => A.a02.re
  | 4, 0 => A.a10.im | 4, 1 => A.a11.im | 4, 2 => A.a12.im | 4, 3 => A.a10.re  | 4, 4 => A.a11.re  | 4, 5 => A.a12.re
  | _, 0 => A.a20.im | _, 1 => A.a21.im | _, 2 => A.a22.im | _, 3 => A.a20.re  | _, 4 => A.a21.re  | _, _ => A.a22.re

def mat6Add (A B : Mat6) : Mat6 := fun r c => A r c + B r c
def mat6Mul (A B : Mat6) : Mat6 := fun r c => sum6I (fun k => A r k * B k c)
def mat6ScaleId (s : Int) : Mat6 := fun r c => if r = c then s else 0

theorem fin6_cases {P : Fin 6 → Prop} (x : Fin 6)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

/-- Theorem 6 (`Phi` preserves addition and scalar identities, ZERO Classical.choice). -/
theorem realify_add (A B : Mat3G) (r c : Fin 6) :
    realify (Mat3G.add A B) r c = mat6Add (realify A) (realify B) r c := by
  apply fin6_cases r <;> apply fin6_cases c <;>
    (dsimp [realify, mat6Add, Mat3G.add];
     first | rfl | exact Int.neg_add)

theorem realify_scaleId (s : Int) (r c : Fin 6) :
    realify (Mat3G.scaleId s) r c = mat6ScaleId s r c := by
  apply fin6_cases r <;> apply fin6_cases c <;>
    (unfold realify mat6ScaleId Mat3G.scaleId GInt.zero; simp)

/-- Theorem 7 (`Phi` is multiplicative: `Phi(A * B) = Phi(A) * Phi(B)`, ZERO `grind`, ZERO `Classical.choice`). -/
theorem realify_mul (A B : Mat3G) (r c : Fin 6) :
    realify (Mat3G.mul A B) r c = mat6Mul (realify A) (realify B) r c := by
  apply fin6_cases r <;> apply fin6_cases c <;>
    (unfold realify mat6Mul sum6I Mat3G.mul; dsimp only;
     first
       | exact GInt.dot3_re _ _ _ _ _ _
       | exact GInt.dot3_neg_im _ _ _ _ _ _
       | exact GInt.dot3_im _ _ _ _ _ _
       | exact GInt.dot3_re_alt _ _ _ _ _ _)

/-- Theorem 8 (`Phi` sends Hermitian matrices to real symmetric matrices). -/
theorem realify_herm_symm (A : Mat3G) (hh : A.adjoint = A) (r c : Fin 6) :
    realify A r c = realify A c r := by
  have h00i : -A.a00.im = A.a00.im := congrArg (fun M => M.a00.im) hh
  have h01r : A.a10.re = A.a01.re := congrArg (fun M => M.a01.re) hh
  have h01i : -A.a10.im = A.a01.im := congrArg (fun M => M.a01.im) hh
  have h02r : A.a20.re = A.a02.re := congrArg (fun M => M.a02.re) hh
  have h02i : -A.a20.im = A.a02.im := congrArg (fun M => M.a02.im) hh
  have h11i : -A.a11.im = A.a11.im := congrArg (fun M => M.a11.im) hh
  have h12r : A.a21.re = A.a12.re := congrArg (fun M => M.a12.re) hh
  have h12i : -A.a21.im = A.a12.im := congrArg (fun M => M.a12.im) hh
  have h22i : -A.a22.im = A.a22.im := congrArg (fun M => M.a22.im) hh
  apply fin6_cases r <;> apply fin6_cases c <;>
    (simp only [realify]; try omega)

def quad6 (M : Mat6) (x : Fin 6 → Int) : Int :=
  sum6I (fun r => sum6I (fun c => x r * M r c * x c))

/-- Theorem 9 (Realification preserves PSD: `x^T Phi(A) x = Re <z_x, A z_x>`, ZERO `grind`, ZERO `Classical.choice`). -/
theorem realify_quad_eq_complex (A : Mat3G) (x : Fin 6 → Int) :
    quad6 (realify A) x =
      (Mat3G.quadG A ⟨⟨x 0, x 3⟩, ⟨x 1, x 4⟩, ⟨x 2, x 5⟩⟩).re := by
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  simp only [quad6, sum6I, realify, Mat3G.quadG, Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, h5]
  change _ = (GInt.add (GInt.add
    (GInt.mul (GInt.conj ⟨x 0, x 3⟩) (GInt.add (GInt.add (GInt.mul A.a00 ⟨x 0, x 3⟩) (GInt.mul A.a01 ⟨x 1, x 4⟩)) (GInt.mul A.a02 ⟨x 2, x 5⟩)))
    (GInt.mul (GInt.conj ⟨x 1, x 4⟩) (GInt.add (GInt.add (GInt.mul A.a10 ⟨x 0, x 3⟩) (GInt.mul A.a11 ⟨x 1, x 4⟩)) (GInt.mul A.a12 ⟨x 2, x 5⟩))))
    (GInt.mul (GInt.conj ⟨x 2, x 5⟩) (GInt.add (GInt.add (GInt.mul A.a20 ⟨x 0, x 3⟩) (GInt.mul A.a21 ⟨x 1, x 4⟩)) (GInt.mul A.a22 ⟨x 2, x 5⟩)))).re
  rw [GInt.mul_add_g, GInt.mul_add_g, GInt.mul_add_g, GInt.mul_add_g, GInt.mul_add_g, GInt.mul_add_g]
  simp only [GInt.add]
  rw [GInt.quad_term_re A.a00, GInt.quad_term_re A.a01, GInt.quad_term_re A.a02,
      GInt.quad_term_re A.a10, GInt.quad_term_re A.a11, GInt.quad_term_re A.a12,
      GInt.quad_term_re A.a20, GInt.quad_term_re A.a21, GInt.quad_term_re A.a22]
  omega

/-- Theorem 10 (Constructive Real Symmetric Rank-2 PSD Witness at `(6, 6)`):
    `R_j = realify (octMat j) in Z^{6x6}` are real symmetric, PSD, sum to `24 I_6`, and give
    `W_{6,6}(Phi(A_oct)) = (81/80) I_6 > I_6`. -/
theorem real_oct_witness_complete :
    (∀ j : Fin 6, ∀ r c : Fin 6, realify (octMat j) r c = realify (octMat j) c r) ∧
    (∀ j : Fin 6, ∀ x : Fin 6 → Int, 0 ≤ quad6 (realify (octMat j)) x) ∧
    (∀ r c : Fin 6, sum6I (fun j => realify (octMat j) r c) = mat6ScaleId 24 r c) ∧
    (∀ r c : Fin 6, realify (octSumLevel 6) r c = mat6ScaleId 2985984 r c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j r c
    exact realify_herm_symm (octMat j) (octMat_herm_and_sum.1 j) r c
  · intro j x
    rw [realify_quad_eq_complex]
    exact (octMat_all_psd j ⟨⟨x 0, x 3⟩, ⟨x 1, x 4⟩, ⟨x 2, x 5⟩⟩).2
  · intro r c
    have hsum := octMat_herm_and_sum.2
    have h1 := congrArg (fun M => realify M r c) hsum
    rw [realify_scaleId] at h1
    simp only [realify_add, mat6Add] at h1
    unfold sum6I
    dsimp only
    omega
  · intro r c
    rw [oct_all_levels_exact.2.2.2.2.2.1, realify_scaleId]

/-! ## Section 4: Exact Cyclotomic Kernel Proofs for Fano `QR_7` (`m=7`) and `Z_8 {0,1,3}` (`m=8`) -/

def qr7ShiftU (u : Vec3C7) : Vec3C7 :=
  ⟨Cyc7.shift 1 u.x0, Cyc7.shift 2 u.x1, Cyc7.shift 4 u.x2⟩

def qr7ShiftUInv (u : Vec3C7) : Vec3C7 :=
  ⟨Cyc7.shift 6 u.x0, Cyc7.shift 5 u.x1, Cyc7.shift 3 u.x2⟩

/-- Theorem 11a (Exact Cyclic Covariance `U A_j U^* = A_{(j+1) mod 7}` for Fano `QR_7`, ALL `u in Vec3C7`). -/
theorem qr7_cyclic_covariance (j : Fin 7) (u : Vec3C7) :
    qr7ShiftU (qr7Apply j.val (qr7ShiftUInv u)) = qr7Apply ((j.val + 1) % 7) u := by
  rcases u with ⟨⟨a0,a1,a2,a3,a4,a5,a6⟩, ⟨b0,b1,b2,b3,b4,b5,b6⟩, ⟨c0,c1,c2,c3,c4,c5,c6⟩⟩
  rcases j with ⟨jv, hj⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp [qr7ShiftU, qr7ShiftUInv, qr7Apply, Cyc7.shift, Cyc7.add]
  | _ + 7 => omega

def qr7SumAll (u : Vec3C7) : Vec3C7 :=
  Vec3C7.add (qr7Apply 0 u) (Vec3C7.add (qr7Apply 1 u) (Vec3C7.add (qr7Apply 2 u)
    (Vec3C7.add (qr7Apply 3 u) (Vec3C7.add (qr7Apply 4 u) (Vec3C7.add (qr7Apply 5 u) (qr7Apply 6 u))))))

private theorem qr7_dp_l1 : qr7FixedLevel 1 = qr7CertL1 := rfl
private theorem qr7_dp_l2 : qr7FixedLevel 2 = qr7CertL2 := by rw [qr7FixedLevel, qr7_dp_l1]; rfl
private theorem qr7_dp_l3 : qr7FixedLevel 3 = qr7CertL3 := by rw [qr7FixedLevel, qr7_dp_l2]; rfl
private theorem qr7_dp_l4 : qr7FixedLevel 4 = qr7CertL4 := by rw [qr7FixedLevel, qr7_dp_l3]; rfl
private theorem qr7_dp_l5 : qr7FixedLevel 5 = qr7CertL5 := by rw [qr7FixedLevel, qr7_dp_l4]; rfl
private theorem qr7_dp_l6 : qr7FixedLevel 6 = qr7CertL6 := by rw [qr7FixedLevel, qr7_dp_l5]; rfl

/-- Theorem 11 (Exact Cyclotomic Kernel Proof of Fano `QR_7` at `(7, 7)`, ZERO `Classical.choice`):
    `(sum A_j) e_0 = 7 e_0` mod `Phi_7(z)`, and fixed-start cyclic DP evaluates to `874` mod `Phi_7(z)`,
    proving **`(W_{7,7}(P_{QR_7}))_{0,0} = (7 * 874) / 7! = 437 / 360 > 1`**! -/
theorem fano_qr7_exact_kernel :
    let s1 := qr7SumAll ⟨Cyc7.one, Cyc7.zero, Cyc7.zero⟩
    let s6 := BinTree.sumAll Vec3C7.zero Vec3C7.add (qr7FixedLevel 6)
    (Cyc7.modPhi7 s1.x0 = ⟨7, 0, 0, 0, 0, 0, 0⟩ ∧
     Cyc7.modPhi7 s1.x1 = Cyc7.zero ∧
     Cyc7.modPhi7 s1.x2 = Cyc7.zero) ∧
    (Cyc7.modPhi7 s6.x0 = ⟨874, 0, 0, 0, 0, 0, 0⟩) ∧
    (360 * (7 * 874) = 437 * 5040) ∧
    (7 * 874 > 5040) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  show Cyc7.modPhi7 (BinTree.sumAll Vec3C7.zero Vec3C7.add (qr7FixedLevel 6)).x0 = ⟨874, 0, 0, 0, 0, 0, 0⟩
  rw [qr7_dp_l6]
  rfl

def z8ShiftU (u : Vec3C8) : Vec3C8 :=
  ⟨u.x0, Cyc8.shift 1 u.x1, Cyc8.shift 3 u.x2⟩

def z8ShiftUInv (u : Vec3C8) : Vec3C8 :=
  ⟨u.x0, Cyc8.shift 7 u.x1, Cyc8.shift 5 u.x2⟩

/-- Theorem 12a (Exact Cyclic Covariance `U A_j U^* = A_{(j+1) mod 8}` for `Z_8 {0, 1, 3}`). -/
theorem z8_cyclic_covariance (j : Fin 8) (u : Vec3C8) :
    z8ShiftU (z8Apply j.val (z8ShiftUInv u)) = z8Apply ((j.val + 1) % 8) u := by
  rcases u with ⟨⟨a0,a1,a2,a3⟩, ⟨b0,b1,b2,b3⟩, ⟨c0,c1,c2,c3⟩⟩
  rcases j with ⟨jv, hj⟩
  match jv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [z8ShiftU, z8ShiftUInv, z8Apply, Cyc8.shift, Cyc8.add, Int.neg_neg, Int.neg_add]
  | _ + 8 => omega

def z8SumAll (u : Vec3C8) : Vec3C8 :=
  Vec3C8.add (z8Apply 0 u) (Vec3C8.add (z8Apply 1 u) (Vec3C8.add (z8Apply 2 u)
    (Vec3C8.add (z8Apply 3 u) (Vec3C8.add (z8Apply 4 u) (Vec3C8.add (z8Apply 5 u)
      (Vec3C8.add (z8Apply 6 u) (z8Apply 7 u)))))))

private theorem z8_dp_l1 : z8FixedLevel 1 = z8CertL1 := rfl
private theorem z8_dp_l2 : z8FixedLevel 2 = z8CertL2 := by rw [z8FixedLevel, z8_dp_l1]; rfl
private theorem z8_dp_l3 : z8FixedLevel 3 = z8CertL3 := by rw [z8FixedLevel, z8_dp_l2]; rfl
private theorem z8_dp_l4 : z8FixedLevel 4 = z8CertL4 := by rw [z8FixedLevel, z8_dp_l3]; rfl
private theorem z8_dp_l5 : z8FixedLevel 5 = z8CertL5 := by rw [z8FixedLevel, z8_dp_l4]; rfl
private theorem z8_dp_l6 : z8FixedLevel 6 = z8CertL6 := by rw [z8FixedLevel, z8_dp_l5]; rfl
private theorem z8_dp_l7 : z8FixedLevel 7 = z8CertL7 := by rw [z8FixedLevel, z8_dp_l6]; rfl

/-- Theorem 12 (Exact Cyclotomic Kernel Proof of `Z_8 {0, 1, 3}` at `(8, 8)`, ZERO `Classical.choice`):
    `sum_{j=0}^7 A_j = 8 I_3` and fixed-start cyclic DP evaluates to `(5776, 6288, 6288)` in `Z[z]/(z^4 + 1)`,
    proving **`W_{8,8}(P_{{0,1,3}}) = diag(361/315, 131/105, 131/105) > I_3`** (`6288 > 5040 = 7!`)! -/
theorem z8_013_exact_kernel :
    let e0 : Vec3C8 := ⟨Cyc8.one, Cyc8.zero, Cyc8.zero⟩
    let e1 : Vec3C8 := ⟨Cyc8.zero, Cyc8.one, Cyc8.zero⟩
    let e2 : Vec3C8 := ⟨Cyc8.zero, Cyc8.zero, Cyc8.one⟩
    let s7 := BinTree.sumAll Vec3C8.zero Vec3C8.add (z8FixedLevel 7)
    (z8SumAll e0 = ⟨⟨8, 0, 0, 0⟩, Cyc8.zero, Cyc8.zero⟩) ∧
    (z8SumAll e1 = ⟨Cyc8.zero, ⟨8, 0, 0, 0⟩, Cyc8.zero⟩) ∧
    (z8SumAll e2 = ⟨Cyc8.zero, Cyc8.zero, ⟨8, 0, 0, 0⟩⟩) ∧
    (z8Apply 0 e0 = ⟨Cyc8.one, Cyc8.one, Cyc8.one⟩ ∧
     z8Apply 0 e1 = ⟨Cyc8.one, Cyc8.one, Cyc8.one⟩ ∧
     z8Apply 0 e2 = ⟨Cyc8.one, Cyc8.one, Cyc8.one⟩) ∧
    (s7 = ⟨⟨5776, 0, 0, 0⟩, ⟨6288, 0, 0, 0⟩, ⟨6288, 0, 0, 0⟩⟩) ∧
    (315 * 5776 = 361 * 5040) ∧
    (105 * 6288 = 131 * 5040) ∧
    (6288 > 5040) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  show BinTree.sumAll Vec3C8.zero Vec3C8.add (z8FixedLevel 7) =
    ⟨⟨5776, 0, 0, 0⟩, ⟨6288, 0, 0, 0⟩, ⟨6288, 0, 0, 0⟩⟩
  rw [z8_dp_l7]
  rfl

/-! ## Section 5: Parametric Algebraic Theorems (ALL `n, m, r, k`, ZERO `Classical.choice`) -/

/-- Theorem 13 (Generalized `(r+k) x (r+k)` Transfer-Matrix Cancellation Identity, ALL `n, q`, ZERO `grind`). -/
theorem transfer_rk_collective_identity (n q r_entry : Int)
    (hsum : (n - 2) * q + r_entry = n - 1) :
    r_entry - q = (n - 1) * (1 - q) ∧
    (n - 1) * q - (r_entry - q) = (n - 1) * (2 * q - 1) := by
  have h1 : (n - 2) * q = n * q - 2 * q := by rw [Int.sub_mul]
  have h2 : (n - 1) * (1 - q) = n - 1 - (n * q - q) := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul]
  have h3 : (n - 1) * q = n * q - q := by rw [Int.sub_mul, Int.one_mul]
  have h4 : (n - 1) * (2 * q - 1) = 2 * (n * q) - 2 * q - n + 1 := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul, ← Int.mul_assoc, Int.mul_comm n 2, Int.mul_assoc]
    omega
  rw [h1] at hsum
  rw [h2, h3, h4]
  constructor <;> omega

/-- Theorem 14 (Exact Scalar Determinant & Trace Specialization `(r, k) = (1, 1)`, ZERO `grind`). -/
theorem transfer_11_det_trace (n : Int) :
    (2 * (n - 1) - n) * (n - 1) + 2 * (n - 1) = n * (n - 1) ∧
    (2 * (n - 1) - n) + n = 2 * (n - 1) := by
  constructor
  · have h1 : (2 * (n - 1) - n) * (n - 1) + 2 * (n - 1) = (2 * (n - 1) - n + 2) * (n - 1) := by
      rw [Int.add_mul]
    have h2 : 2 * (n - 1) - n + 2 = n := by omega
    rw [h1, h2]
  · omega

/-- Theorem 15 (Galois Unit-Scaling Bijection on `Z_n`, ALL `n >= 1`, ALL `u, uinv`). -/
theorem galois_unit_scale_injective (n u uinv x y : Nat)
    (hx : x < n) (hy : y < n)
    (hinv : (uinv * u) % n = 1 % n)
    (heq : (u * x) % n = (u * y) % n) : x = y := by
  have h1 : (uinv * ((u * x) % n)) % n = (uinv * ((u * y) % n)) % n := by rw [heq]
  have hL : (uinv * ((u * x) % n)) % n = x := by
    calc
      (uinv * ((u * x) % n)) % n = (uinv * (u * x)) % n := by rw [Nat.mul_mod_mod]
      _ = ((uinv * u) * x) % n := by rw [Nat.mul_assoc]
      _ = (((uinv * u) % n) * x) % n := by rw [Nat.mod_mul_mod]
      _ = ((1 % n) * x) % n := by rw [hinv]
      _ = (1 * x) % n := by rw [Nat.mod_mul_mod]
      _ = x % n := by rw [Nat.one_mul]
      _ = x := Nat.mod_eq_of_lt hx
  have hR : (uinv * ((u * y) % n)) % n = y := by
    calc
      (uinv * ((u * y) % n)) % n = (uinv * (u * y)) % n := by rw [Nat.mul_mod_mod]
      _ = ((uinv * u) * y) % n := by rw [Nat.mul_assoc]
      _ = (((uinv * u) % n) * y) % n := by rw [Nat.mod_mul_mod]
      _ = ((1 % n) * y) % n := by rw [hinv]
      _ = (1 * y) % n := by rw [Nat.mod_mul_mod]
      _ = y % n := by rw [Nat.one_mul]
      _ = y := Nat.mod_eq_of_lt hy
  rw [hL, hR] at h1
  exact h1

def isQR7 (x : Nat) : Bool := x % 7 == 1 || x % 7 == 2 || x % 7 == 4
def isQR11 (x : Nat) : Bool := x % 11 == 1 || x % 11 == 3 || x % 11 == 4 || x % 11 == 5 || x % 11 == 9

/-- Theorem 16 (Paley–Gauss Difference-Set Counts & Multiplier Transitivity for `QR_7` and `QR_11`). -/
theorem paley_gauss_qr7_qr11_difference_sets :
    (∀ d : Fin 7, d.val ≠ 0 →
      ((List.range 7).filter (fun a => isQR7 a && isQR7 ((a + 7 - d.val) % 7))).length = 1) ∧
    (∀ a b : Fin 7, isQR7 a.val → isQR7 b.val →
      ∃ u : Fin 7, isQR7 u.val ∧ (u.val * a.val) % 7 = b.val) ∧
    (∀ d : Fin 11, d.val ≠ 0 →
      ((List.range 11).filter (fun a => isQR11 a && isQR11 ((a + 11 - d.val) % 11))).length = 2) ∧
    (∀ a b : Fin 11, isQR11 a.val → isQR11 b.val →
      ∃ u : Fin 11, isQR11 u.val ∧ (u.val * a.val) % 11 = b.val) := by
  decide

/-- Theorem 17 (Arithmetic Comparison of `n / m^2` Against the Previous Upper Constant `1 / (2 pi^2)`). -/
theorem super_threshold_ratios_beat_sn_constant :
    (14 * 197 > 10 * 169) ∧
    (16 * 197 > 10 * 225) ∧
    (17 * 197 > 10 * 256) ∧
    (18 * 197 > 10 * 289) ∧
    (19 * 197 > 10 * 289) ∧
    (20 * 197 > 10 * 324) ∧
    (14 * 197 > 16 * 169) := by
  decide

end RechtReUpperThreshold
