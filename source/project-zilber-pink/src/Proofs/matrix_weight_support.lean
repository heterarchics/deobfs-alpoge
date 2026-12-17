import Proofs.weight_lattice_factorization
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
variable {n l p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : sq_matrix n A} {x y Z Z' : vec_2 n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def multiplicative_submultiplicative (S : Set (Fin l → ℤ)) (g : sq_matrix n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def vector_weight_support (S : Set (Fin l → ℤ)) (x : vec_2 n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem multiplicative_submultiplicative.mul (a : multiplicative_submultiplicative H S g) (b : multiplicative_submultiplicative H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : multiplicative_submultiplicative H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem multiplicative_submultiplicative.map_submodule_by_linear (a : multiplicative_submultiplicative H S g) (b : vector_weight_support H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : vector_weight_support H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem multiplicative_submultiplicative.add (a : multiplicative_submultiplicative H S g) (b : multiplicative_submultiplicative H S g') : multiplicative_submultiplicative H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem multiplicative_submultiplicative.smul (a : multiplicative_submultiplicative H S g) (c : A) : multiplicative_submultiplicative H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem multiplicative_submultiplicative.map (a : multiplicative_submultiplicative H S g) (τ : A →+* B) : multiplicative_submultiplicative H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem vector_weight_support.add (a : vector_weight_support H S x) (b : vector_weight_support H S y) : vector_weight_support H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem vector_weight_support.smul (a : vector_weight_support H S x) (c : A) : vector_weight_support H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem vector_weight_support.neg_2 (a : vector_weight_support H S x) : vector_weight_support H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem vector_weight_support.map (a : vector_weight_support H S x) (τ : A →+* B) : vector_weight_support H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem diagonal_matrix_weight_support (h : 0 ∈ S) (d : Fin n → A) : multiplicative_submultiplicative H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem ad_formula_weight_support_and_adic_conditions (x : vec_2 n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem vector_weight_support.ad (a : vector_weight_support H S x) : multiplicative_submultiplicative H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ad_formula_weight_support_and_adic_conditions x i j ▸ e)
  rw [H.to_onnf_abbrev c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem multiplicative_submultiplicative.of_stab (M : AddSubmonoid (Fin l → ℤ)) (a : multiplicative_submultiplicative H M g) (r : IsRegular g.det) (b : multiplicative_submultiplicative H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : multiplicative_submultiplicative H S k := by
  have m : ∀ q : Polynomial A, multiplicative_submultiplicative H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact diagonal_matrix_weight_support M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem multiplicative_submultiplicative.action_preserves_membership (M : AddSubmonoid (Fin l → ℤ)) (a : multiplicative_submultiplicative H M g) (u : IsUnit g.det) : multiplicative_submultiplicative H M g⁻¹ :=
  a.of_stab M u.isRegular (by rw [nonsing_inv_mul _ u]; exact diagonal_matrix_weight_support M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def to_nat_primrec : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem iff_nonneg : strict_weight_vanishing H μ g ↔ multiplicative_submultiplicative H (to_nat_primrec μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem relation_mul_limit_integral_valuation (a : strict_weight_vanishing H μ g) (b : strict_weight_vanishing H μ g') : strict_weight_vanishing H μ (g * g') :=
  iff_nonneg.2 ((iff_nonneg.1 a).mul (iff_nonneg.1 b) fun _ s _ t => (to_nat_primrec μ).add_mem s t)
theorem product_inverse_in_S (a : strict_weight_vanishing H μ g) (u : IsUnit g.det) : strict_weight_vanishing H μ g⁻¹ := iff_nonneg.2 ((iff_nonneg.1 a).action_preserves_membership _ u)
theorem cancel_2 (a : strict_weight_vanishing H μ g) (r : IsRegular g.det) (b : strict_weight_vanishing H μ (k * g)) : strict_weight_vanishing H μ k :=
  iff_nonneg.2 ((iff_nonneg.1 a).of_stab _ r (iff_nonneg.1 b) fun _ s _ t => (to_nat_primrec μ).add_mem s t)
theorem quotient_ker_map_first (a : strict_weight_vanishing H μ g) (τ : A →+* B) : strict_weight_vanishing H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem map_ad_map (τ : A →+* B) (v : vec_2 n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [ad_formula_weight_support_and_adic_conditions]
theorem phi_mul_vec_compat (τ : A →+* B) (G : sq_matrix n A) (v : vec_2 n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem map_congruence (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : vec_2 n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : vec_2 n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      phi_mul_vec_compat, map_ad_map, map_ad_map, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem bounded_det_F (a : weight_condition_and_lattice_diff H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem one_weight_support_and_adic_conditions : weight_condition_and_lattice_diff H Λ (1 : sq_matrix n A) := ⟨⟨isUnit_one, fun x => by simp⟩, diagonal_matrix_weight_support (H := H) (S := Λ) Λ.zero_mem _⟩
theorem bounded_mul_F (a : weight_condition_and_lattice_diff H Λ g) (b : weight_condition_and_lattice_diff H Λ g') : weight_condition_and_lattice_diff H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.parabolic_automorphism_structure.mul a.1.2 b.1.2⟩, multiplicative_submultiplicative.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem action_inverse_id (a : weight_condition_and_lattice_diff H Λ g) : weight_condition_and_lattice_diff H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.parabolic_automorphism_structure.action_preserves_membership a.1.2 (mul_nonsing_inv _ (bounded_det_F a))⟩,
  multiplicative_submultiplicative.action_preserves_membership Λ.toAddSubmonoid a.2 (bounded_det_F a)⟩
theorem map_weight_support_and_adic_conditions_3 (a : weight_condition_and_lattice_diff H Λ g) (τ : A →+* B) : weight_condition_and_lattice_diff H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using map_congruence τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, multiplicative_submultiplicative.map (H := H) (S := Λ) a.2 τ⟩
theorem inv_map_ring_hom (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem map_weight_support_and_adic_conditions_4 (τ : A →+* B) : (weight_condition_commute_frobenius p H μ A).map τ = weight_condition_commute_frobenius p H μ B := by
  rw [weight_condition_commute_frobenius, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem regular_element_cancellation_weight_support_and_adic_conditions (r : IsRegular (p : A)) (e : weight_condition_commute_frobenius p H μ A * g = weight_condition_commute_frobenius p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem regular_scalar_cancellation {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure hypothesis_structure_nonzero_weights : Prop where
  k : IsUnit (transpose_relation H.L A).det
  scaled_matrix_entry_expansion : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem ring_hom_map_identity_matrix (τ : A →+* B) : (transpose_relation H.L A).map τ = transpose_relation H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem lift_preserves_property_probabilistic_independence_bounds (s : algebraic_group_decomposition.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A := by
  refine ⟨(transpose_relation H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (transpose_relation H.L A).det = (transpose_relation H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (ring_hom_map_identity_matrix _))).symm
  exact ⟨d A ▸ u _ (fun z => s.transpose_relation (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def weight_diagonal_matrix (A : Type) [CommRing A] : sq_matrix n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def matrix_mv_polynomial_entries (A : Type) [CommRing A] : sq_matrix n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def prod_X_sub_C (g : sq_matrix n A) : sq_matrix n A := matrix_mv_polynomial_entries H μ A * g * matrix_mv_polynomial_entries H μ A + (1 - matrix_mv_polynomial_entries H μ A)
theorem matroid_structure_entropy_decomposition_determinant_4 : matrix_mv_polynomial_entries H μ A * matrix_mv_polynomial_entries H μ A = matrix_mv_polynomial_entries H μ A := by
  rw [matrix_mv_polynomial_entries, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem diag_weight_shift (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : vec_2 n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, ad_formula_weight_support_and_adic_conditions, ad_formula_weight_support_and_adic_conditions, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.to_onnf_abbrev q j i z, add_dotProduct])]; ring
theorem transpose_sign_identity : (matrix_mv_polynomial_entries H (-μ) A)ᵀ * transpose_relation H.L A = transpose_relation H.L A * matrix_mv_polynomial_entries H μ A := Matrix.ext fun i j => by
  rw [matrix_mv_polynomial_entries, matrix_mv_polynomial_entries, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [transpose_relation, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.to_onnf_abbrev i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.to_onnf_abbrev j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace hypothesis_structure_nonzero_weights
variable (G : hypothesis_structure_nonzero_weights H μ A)
include G
theorem map (τ : A →+* B) : hypothesis_structure_nonzero_weights H μ B := ⟨(τ.map_det (transpose_relation H.L A)).trans (congrArg det (ring_hom_map_identity_matrix τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.scaled_matrix_entry_expansion.map τ, G.w⟩
theorem neg_2 : hypothesis_structure_nonzero_weights H (-μ) A := ⟨G.k, G.scaled_matrix_entry_expansion, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem iterate_R_ge_two : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.scaled_matrix_entry_expansion))
theorem ad_injective_via_dot_product (h : ∀ y, y ⬝ᵥ transpose_relation H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show transpose_relation H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.ad_injective_via_dot_product fun z => by
  rw [L.ad_trace_bilinear_form, L.ad_subtractive_simultaneous_diagonalization_lie, e, sub_self, mul_zero, trace_zero])
theorem e2_matrix_product (a : multiplicative_submultiplicative H S (ad H.L A x)) : vector_weight_support H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [ad_formula_weight_support_and_adic_conditions, ad_formula_weight_support_and_adic_conditions]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.to_onnf_abbrev c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (vector_weight_support.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem le_exp_sub_one : ∃ h, ad H.L A h = weight_diagonal_matrix H μ A := by
  obtain ⟨h, e⟩ : ∃ h, transpose_relation H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * weight_diagonal_matrix H μ A).trace :=
    ⟨(transpose_relation H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - weight_diagonal_matrix H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.ad_trace_bilinear_form, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (weight_diagonal_matrix H μ A *ᵥ x) = weight_diagonal_matrix H μ A * ad H.L A x - ad H.L A x * weight_diagonal_matrix H μ A := fun x => Matrix.ext fun i j => by
    rw [weight_diagonal_matrix, Matrix.sub_apply, diagonal_mul, mul_diagonal, ad_formula_weight_support_and_adic_conditions, ad_formula_weight_support_and_adic_conditions, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.to_onnf_abbrev q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.ad_injective_via_dot_product fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.ad_trace_bilinear_form, sub_mulVec, L.ad_subtractive_simultaneous_diagonalization_lie, d, L.ad_antisymmetry_lie_algebra_adjoint_properties, L.ad_antisymmetry_lie_algebra_adjoint_properties]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : vec_2 n A := G.le_exp_sub_one.choose
theorem ad_h_maps_to_mu : ad H.L A G.h = weight_diagonal_matrix H μ A := G.le_exp_sub_one.choose_spec
theorem h_satisfies_weight_zero : vector_weight_support H {0} G.h := G.e2_matrix_product (G.ad_h_maps_to_mu ▸ diagonal_matrix_weight_support (Set.mem_singleton 0) _)
theorem h_base_change (τ : A →+* B) (G' : hypothesis_structure_nonzero_weights H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [map_ad_map, ad_h_maps_to_mu, ad_h_maps_to_mu, weight_diagonal_matrix, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem zero_is_symplectic (a : multiplicative_submultiplicative H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : main_arithmetic_geometry_results H μ Λ Z) : multiplicative_submultiplicative H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := vector_weight_support.ad fun i e => (a i e).1
theorem ad_orthogonality (a : main_arithmetic_geometry_results H μ Λ Z) (b : main_arithmetic_geometry_results H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).map_submodule_by_linear (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem three_way_shifted_sum {Z'' : vec_2 n A} (a : main_arithmetic_geometry_results H μ Λ Z) (b : main_arithmetic_geometry_results H μ Λ Z') (c : main_arithmetic_geometry_results H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.zero_is_symplectic ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem exp_addition_formula (a : main_arithmetic_geometry_results H μ Λ Z) (b : main_arithmetic_geometry_results H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, G.ad_orthogonality b a, L.ad_zero_simultaneous_diagonalization_lie]
  simp only [ex, L.ad_additive_adjoint_structure_constants, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.three_way_shifted_sum a a b,
    G.three_way_shifted_sum a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.iterate_R_ge_two • (ad H.L A Z * ad H.L A Z')
omit G in
theorem complex_exponential_at_zero_equals_one : ex H (0 : vec_2 n A) = 1 := by simp [ex, L.ad_zero_simultaneous_diagonalization_lie]
theorem ex_negation_inverse (a : main_arithmetic_geometry_results H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.exp_addition_formula (vector_weight_support.neg_2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, complex_exponential_at_zero_equals_one]
theorem ex_base_change (τ : A →+* B) (Z : vec_2 n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.iterate_R_ge_two).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).iterate_R_ge_two
  rw [ex, ex, map_ad_map, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem ex_mul_vec_eq_id (a : main_arithmetic_geometry_results H μ Λ Z) : weight_condition_and_lattice_diff H Λ (ex H Z) := by
  have s : multiplicative_submultiplicative H Λ (ad H.L A Z) := vector_weight_support.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.ex_negation_inverse a)), fun x => ?_⟩, ((diagonal_matrix_weight_support (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (multiplicative_submultiplicative.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.three_way_shifted_sum a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_antisymmetry_lie_algebra_adjoint_properties, zero_mulVec, L.ad_zero_simultaneous_diagonalization_lie] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_antisymmetry_lie_algebra_adjoint_properties]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := regular_scalar_cancellation G.scaled_matrix_entry_expansion.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.iterate_R_ge_two • (a * (b * a) - b * (a * a))
theorem ex_properties (a : main_arithmetic_geometry_results H μ Λ Z) (b : main_arithmetic_geometry_results H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.ad_orthogonality a b, mulVec_zero, smul_zero, add_zero]
theorem ex_mul_vec_add_shift (a : main_arithmetic_geometry_results H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, ad_h_maps_to_mu]
    ext i
    by_cases z : Z i = 0
    · simp [weight_diagonal_matrix, mulVec_diagonal, z]
    · simp [weight_diagonal_matrix, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.ad_orthogonality a a, smul_zero, add_zero]
end hypothesis_structure_nonzero_weights

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
