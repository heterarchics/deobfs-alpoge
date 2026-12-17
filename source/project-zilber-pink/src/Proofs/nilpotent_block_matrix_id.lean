import Proofs.theta_nullstellensatz
import Proofs.matrix_complex_conjugation

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.galois_descent_framework
open Matrix Complex matrix_quadratic_form_bounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def i_two_ge_one (G : ℕ) : Matrix (fin_g_coproduct G) (Fin G) ℂ := fromRows 1 0
def delta_eq_difference (G : ℕ) : Matrix (Fin G) (fin_g_coproduct G) ℂ := fromCols 0 1
def q_nonneg (Δ : triplet_structure G) : matrix_over G ℂ := fromBlocks 0 Δ 0 0

theorem matrix_identity_decomposition_theta_function_analytic_deformation (T : triplet_structure G) : i_two_ge_one G * tau_matrix T + extract_row_from_torus T * delta_eq_difference G = 1 := by
  rw [i_two_ge_one, delta_eq_difference, tau_matrix, extract_row_from_torus, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem matrix_product_nilpotent (T : triplet_structure G) : tau_matrix T * extract_row_from_torus T = 0 := by simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]
theorem block_matrix_squared_zero (Δ : triplet_structure G) : q_nonneg Δ * q_nonneg Δ = 0 := by simp [q_nonneg, fromBlocks_multiply]
theorem exp_neg_2 (Δ : triplet_structure G) : q_nonneg (-Δ) = -q_nonneg Δ := by simp [q_nonneg, fromBlocks_neg]
theorem left_mul_shift (T Δ : triplet_structure G) : tau_matrix (T + Δ) = tau_matrix T * (1 - q_nonneg Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, tau_matrix, tau_matrix, q_nonneg, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem right_mul_shift (T Δ : triplet_structure G) : extract_row_from_torus (T + Δ) = (1 + q_nonneg Δ) * extract_row_from_torus T := by
  rw [Matrix.add_mul, Matrix.one_mul, extract_row_from_torus, extract_row_from_torus, q_nonneg, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def f_i_nonzero (T : triplet_structure G) : matrix_over G ℂ →ₗ[ℂ] triplet_structure G where
  toFun A := tau_matrix T * A * extract_row_from_torus T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def factorial_le_f (T : triplet_structure G) : matrix_over G ℂ →ₗ[ℂ] Matrix (Fin G) (fin_g_coproduct G) ℂ × Matrix (fin_g_coproduct G) (Fin G) ℂ where
  toFun A := (tau_matrix T * A, A * extract_row_from_torus T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem rank_conjugation (U : Submodule ℂ (matrix_over G ℂ)) (T : triplet_structure G) : module_finite_bound U T = finrank ℂ (U.map (f_i_nonzero T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (f_i_nonzero T)))
theorem rank_split_conjugation (U : Submodule ℂ (matrix_over G ℂ)) (T : triplet_structure G) : bilinear_rank U T = finrank ℂ (U.map (factorial_le_f T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (factorial_le_f T)))
theorem rank_formula_two_times_dim (𝔩 : Lie G) (T : triplet_structure G) : theta_series_lie_algebra.product_height 𝔩 T = module_finite_bound (theta_series_lie_algebra.cons_bit 𝔩) T := by
  rw [rank_conjugation, theta_series_lie_algebra.cons_bit, Submodule.map_span, Set.image_image]
  rfl

theorem rank_nullity_theta_function_analytic_deformation {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem kernel_characterization_theta_function_analytic_deformation (T : triplet_structure G) (J : matrix_over G ℂ) (h1 : J * extract_row_from_torus T = I • extract_row_from_torus T) (h2 : tau_matrix T * J = -I • tau_matrix T) (h3 : J * J = -1) :
    LinearMap.ker (f_i_nonzero T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (factorial_le_f T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (fin_g_coproduct G) n ℂ), tau_matrix T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => of_stab i0 ?_⟩
    · have : Z = extract_row_from_torus T * (delta_eq_difference G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← matrix_identity_decomposition_theta_function_analytic_deformation T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (tau_matrix T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : matrix_over G ℂ, Z * extract_row_from_torus T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => of_stab i0 ?_⟩
    · have : Z = Z * i_two_ge_one G * tau_matrix T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← matrix_identity_decomposition_theta_function_analytic_deformation T, Matrix.mul_add, ← Matrix.mul_assoc Z (extract_row_from_torus T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * extract_row_from_torus T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have choice_q_H_pi_bound : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show tau_matrix T * A * extract_row_from_torus T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [ad_map_apply, mul_sub, sub_mul, l1, choice_q_H_pi_bound, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (tau_matrix T * A, A * extract_row_from_torus T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, choice_q_H_pi_bound, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := of_stab i0 (by linear_combination (norm := module) -a - b)
    exact ⟨of_stab two_ne_zero (by linear_combination (norm := module) c + h),
      of_stab two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (matrix_over G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : triplet_structure G) (h : q_nonneg Δ ∈ U) :
    module_finite_bound U (T + Δ) ≤ module_finite_bound U T ∧ bilinear_rank U (T + Δ) ≤ bilinear_rank U T := by
  have e := block_matrix_squared_zero Δ
  have st : ∀ A ∈ U, (1 - q_nonneg Δ) * A * (1 + q_nonneg Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (q_nonneg Δ) (ad (q_nonneg Δ) A) = (2 : ℂ) • -(q_nonneg Δ * A * q_nonneg Δ) := by
      rw [two_smul]
      simp only [ad_map_apply]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ad_map_apply]
    noncomm_ring
  have e1 : (1 + q_nonneg Δ) * (1 - q_nonneg Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [rank_conjugation, rank_split_conjugation]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show tau_matrix T * ((1 - q_nonneg Δ) * A * (1 + q_nonneg Δ)) * extract_row_from_torus T = tau_matrix (T + Δ) * A * extract_row_from_torus (T + Δ)
    simp only [left_mul_shift, right_mul_shift, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (fin_g_coproduct G) ℂ × Matrix (fin_g_coproduct G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (fin_g_coproduct G) ℂ × Matrix (fin_g_coproduct G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - q_nonneg Δ), (1 + q_nonneg Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show tau_matrix T * ((1 - q_nonneg Δ) * A * (1 + q_nonneg Δ)) * (1 - q_nonneg Δ) = tau_matrix (T + Δ) * A
      simp only [left_mul_shift, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + q_nonneg Δ) * ((1 - q_nonneg Δ) * A * (1 + q_nonneg Δ) * extract_row_from_torus T) = A * extract_row_from_torus (T + Δ)
      simp only [right_mul_shift, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem toC_mul_real_matrices (A B : matrix_over G ℚ) : theta_series_lie_algebra.toC (A * B) = theta_series_lie_algebra.toC A * theta_series_lie_algebra.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem toC_sub_real_matrices (A B : matrix_over G ℚ) : theta_series_lie_algebra.toC (A - B) = theta_series_lie_algebra.toC A - theta_series_lie_algebra.toC B := by ext; simp [theta_series_lie_algebra.toC]

theorem bilinear_on_spans (𝔩 : Lie G) : ∀ A ∈ theta_series_lie_algebra.cons_bit 𝔩, ∀ B ∈ theta_series_lie_algebra.cons_bit 𝔩, ad A B ∈ theta_series_lie_algebra.cons_bit 𝔩 := by
  have k : ∀ A : matrix_over G ℂ, (∀ B ∈ 𝔩, ad A (theta_series_lie_algebra.toC B) ∈ theta_series_lie_algebra.cons_bit 𝔩) → ∀ B ∈ theta_series_lie_algebra.cons_bit 𝔩, ad A B ∈ theta_series_lie_algebra.cons_bit 𝔩 := fun A h =>
    show theta_series_lie_algebra.cons_bit 𝔩 ≤ (theta_series_lie_algebra.cons_bit 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (theta_series_lie_algebra.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, toC_sub_real_matrices, toC_mul_real_matrices, toC_mul_real_matrices, ad_map_apply]⟩) A a)
  rwa [ad_map_apply, neg_sub] at this

theorem lie_submodule_idempotent (𝔩 : Lie G) : theta_series_lie_algebra.cons_bit 𝔩 ≤ conjugate_tau (theta_series_lie_algebra.cons_bit 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [matrix_conjugate, theta_series_lie_algebra.toC])

theorem map_j_ideal {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem antisymmetric_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : matrix_over G R} (h : anti_commutes_with_J a) : anti_commutes_with_J (a.map f) := by
  have := congrArg (fun A : matrix_over G R => A.map f) h
  simpa only [anti_commutes_with_J, Matrix.map_add _ (map_add f), Matrix.map_mul, map_j_ideal, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def symm_submodule (G : ℕ) : Submodule ℂ (matrix_over G ℂ) where
  carrier := {a | anti_commutes_with_J a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, anti_commutes_with_J, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [anti_commutes_with_J]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem matrix_ext_on_blocks {R : Type} {A B : matrix_over (g + r) R} (h : ∀ x y, A (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = B (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  exact h i j

theorem block_formula {R : Type} [Field R] (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : theta_series_lie_algebra.neighborhood_structure r R) (x y) :
    submodule_of_sub c a v S (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [submodule_of_sub, fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem map_ring_hom_special_eigenspace_transform_2 {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : matrix_over g R) (v : is_product_function g r R) (s : theta_series_lie_algebra.neighborhood_structure r R) :
    (submodule_of_sub c a v s).map f = submodule_of_sub (f c) (a.map f) (v.map f) (s.map f) := by
  refine matrix_ext_on_blocks fun x y => ?_
  rw [Matrix.map_apply, block_formula, block_formula, ← map_j_ideal f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def tuple_to_linear_map (g r : ℕ) (R : Type) [Field R] : (R × matrix_over g R × is_product_function g r R × theta_series_lie_algebra.neighborhood_structure r R) →ₗ[R] matrix_over (g + r) R where
  toFun p := submodule_of_sub p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := matrix_ext_on_blocks fun x y => by
    simp only [Matrix.add_apply, block_formula]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := matrix_ext_on_blocks fun x y => by
    simp only [Matrix.smul_apply, block_formula]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def bilinear_form_from_column (g r : ℕ) (R : Type) [Field R] : is_product_function g r R →ₗ[R] is_product_function g r R →ₗ[R] theta_series_lie_algebra.neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun p p' q => by simp only [make_tuple, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [make_tuple, smul_sub])
  (fun p q q' => by simp only [make_tuple, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [make_tuple, smul_sub])

theorem exists_decomposition_symm (m1 : seminorm_axioms) {A : matrix_over (g + r) ℚ} (h : is_block_upper_triangular A) : ∃ c a v S, anti_commutes_with_J a ∧ A = submodule_of_sub c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, matrix_right_inverse, -, matrix_left_inverse⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, matrix_right_inverse, matrix_left_inverse⟩

def lie_representation_data (m1 : seminorm_axioms) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, is_block_upper_triangular A) : growth_data_sorting_network_permutation_bounds (fin_g_coproduct (g + r)) (fin_g_coproduct g) (Fin r) where
  el := tuple_to_linear_map g r ℂ
  make_tuple := bilinear_form_from_column g r ℂ
  sp := symm_submodule g
  h := theta_series_lie_algebra.cons_bit 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (tuple_to_linear_map g r ℂ)).symm)).2
  commutator_x c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := map_ring_hom_special_eigenspace_transform_2 (starRingEnd ℂ) c a b S
  ad_closed_on_sp a h a' h' := by
    have k : anti_commutes_with_J a := h
    have k' : anti_commutes_with_J a' := h'
    show anti_commutes_with_J (a * a' - a' * a)
    simp only [anti_commutes_with_J, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : theta_series_lie_algebra.cons_bit 𝔥 ≤ ((symm_submodule g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (tuple_to_linear_map g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := exists_decomposition_symm m1 (hp B b)
        exact ⟨(_, _, _, _), antisymmetric_map (Rat.castHom ℂ) k, (map_ring_hom_special_eigenspace_transform_2 (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := bilinear_on_spans 𝔥
  hc := lie_submodule_idempotent 𝔥

theorem complexify_preserves_matrix_mul {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B :=
  Matrix.map_mul (f := ofRealHom)

theorem complex_structure_identities (galois_division_valuation : complex_conjugation_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    to_onnf_abbrev T * extract_row_from_torus T = I • extract_row_from_torus T ∧ tau_matrix T * to_onnf_abbrev T = -I • tau_matrix T ∧ to_onnf_abbrev T * to_onnf_abbrev T = -1 := by
  obtain ⟨d, k, -⟩ := galois_division_valuation g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : triplet_structure (g + r), fromCols (0 : triplet_structure (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) =
        -I • fromCols (0 : triplet_structure (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : tau_matrix T * lifted_char_poly_eval T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = -I • (tau_matrix T * lifted_char_poly_eval T) := by
      rw [lifted_char_poly_eval, mul_fromCols, matrix_product_nilpotent]
      exact z _
    rw [to_onnf_abbrev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [to_onnf_abbrev]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (lifted_char_poly_eval T * D) * u' * (D * (lifted_char_poly_eval T)⁻¹) + lifted_char_poly_eval T * this * (lifted_char_poly_eval T)⁻¹ - u

theorem theorem_combining_ld_tb (l1 : inverse_sq_list) (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, is_block_upper_triangular A) {T : triplet_structure (g + r)}
    (h : T ∈ extended_siegel_domain g r) : ∃ x y, (lie_representation_data m1 𝔥 hp).complex_structure_data (to_onnf_abbrev T) (real_cast_bound_at_level (cast_to_complex (delta_i T))) x y := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := (l1 g).1 (delta_i T) h.2
  have sq : real_cast_bound_at_level (cast_to_complex (delta_i T)) * real_cast_bound_at_level (cast_to_complex (delta_i T)) = -1 := by
    rw [← complexify_preserves_matrix_mul, matrix_right_inverse]
    ext i j
    simp [real_cast_bound_at_level, one_apply, apply_ite]
  refine ⟨_, _, (galois_division_valuation g r T h).2.2.1, (complex_structure_identities galois_division_valuation h).2.2, sq, by ext; simp [matrix_conjugate, real_cast_bound_at_level], antisymmetric_map ofRealHom matrix_left_inverse, ?_⟩
  rw [complexify_preserves_matrix_mul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • real_cast_bound_at_level (abs_ev T)

def module_restriction_map (g r : ℕ) (R : Type) [Field R] : matrix_over (g + r) R →ₗ[R] matrix_over g R where
  toFun := submatrix_top_left_sum_type
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dominance_characterization (l1 : inverse_sq_list) (m_divisible_by_three : pade_approximation_main) (lie_algebra_decomp : axiom_dimension_formula) (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) (pair_descent : orbit_topology_axioms) (𝔥 : Lie (g + r)) (T₀ : triplet_structure (g + r))
    (h₀ : theta_series_lie_algebra.good_sequence_properties 𝔥 T₀) (T : triplet_structure (g + r)) (hT : T ∈ extended_siegel_domain g r) :
    theta_series_lie_algebra.good_sequence_properties 𝔥 T ↔ module_finite_bound (theta_series_lie_algebra.cons_bit 𝔥) T ≤ module_finite_bound (theta_series_lie_algebra.cons_bit 𝔥) T₀ ∧ bilinear_rank (theta_series_lie_algebra.cons_bit 𝔥) T ≤ bilinear_rank (theta_series_lie_algebra.cons_bit 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := theorem_combining_ld_tb l1 m1 galois_division_valuation 𝔥 hp a1
  obtain ⟨x, y, P⟩ := theorem_combining_ld_tb l1 m1 galois_division_valuation 𝔥 hp hT
  have fin_n_vector : ∀ T ∈ extended_siegel_domain g r, module_finite_bound (theta_series_lie_algebra.cons_bit 𝔥) T + finrank ℂ ((lie_representation_data m1 𝔥 hp).kernel_sub (to_onnf_abbrev T)) = finrank ℂ (theta_series_lie_algebra.cons_bit 𝔥) ∧
      bilinear_rank (theta_series_lie_algebra.cons_bit 𝔥) T + finrank ℂ ((lie_representation_data m1 𝔥 hp).adjoin_range_T (to_onnf_abbrev T)) = finrank ℂ (theta_series_lie_algebra.cons_bit 𝔥) := fun T h => by
    obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := complex_structure_identities galois_division_valuation h
    obtain ⟨c1, c2⟩ := kernel_characterization_theta_function_analytic_deformation T _ bound_iterated k_leq_R_bound card_le_two_pow_T
    rw [rank_conjugation, rank_split_conjugation, growth_data_sorting_network_permutation_bounds.kernel_sub, growth_data_sorting_network_permutation_bounds.adjoin_range_T, ← c1, ← c2]
    exact ⟨rank_nullity_theta_function_analytic_deformation _ _, rank_nullity_theta_function_analytic_deformation _ _⟩
  obtain ⟨r1, r2⟩ := fin_n_vector T hT
  obtain ⟨minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := fin_n_vector T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((pair_descent g r 𝔥 T₀ ⟨a1, hp, fun A a => bilinear_on_spans 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [rank_formula_two_times_dim, rank_formula_two_times_dim] at e
    have := (P₀.swap_sum_components P h.2.2).1
    omega
  have hf := (P.swap_sum_components P₀ a3).2 (by omega)
  have perm_cond_apply : ∀ (R : Type) [Field R] (c : R) (a : matrix_over g R) (v : is_product_function g r R) S, submatrix_top_left_sum_type (submodule_of_sub c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (module_restriction_map g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := exists_decomposition_symm m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := exists_decomposition_symm m1 (hp B b)
        show submatrix_top_left_sum_type (_ * _ - _ * _) = submatrix_top_left_sum_type _ * submatrix_top_left_sum_type _ - submatrix_top_left_sum_type _ * submatrix_top_left_sum_type _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', perm_cond_apply, perm_cond_apply, perm_cond_apply] }
  have matrix_map_K_to_C : matrix_quadratic_form_bounds.cons_bit 𝔨 = (theta_series_lie_algebra.cons_bit 𝔥).map (module_restriction_map g r ℂ) := by
    rw [theta_series_lie_algebra.cons_bit, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (module_restriction_map g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ real_span_lie 𝔨 ↔ real_cast_bound_at_level Y ∈ (theta_series_lie_algebra.cons_bit 𝔥).map (module_restriction_map g r ℂ) := fun Y => by
    have := ((m_divisible_by_three g).2.2 𝔨).1 Y 0
    rw [show matrix_quadratic_form_bounds.toC (0 : matrix_over g ℝ) = 0 by ext; simp [matrix_quadratic_form_bounds.toC], smul_zero, add_zero, matrix_map_K_to_C] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have global_lift_condition : anti_commuting_with_J 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := exists_decomposition_symm m1 (hp A a)
    show anti_commutes_with_J (submatrix_top_left_sum_type (submodule_of_sub c a' v S))
    rw [perm_cond_apply]
    exact k
  have D_action_on_c_via_phi : matrix_quadratic_form_bounds.good_sequence_properties 𝔨 (delta_i T₀) := ⟨a1.2, global_lift_condition, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact perm_cond_apply ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, shift_two, -⟩ := (lie_algebra_decomp g _).2.1 𝔨 D_action_on_c_via_phi
  have h_shift := (shift_two _).1 ((n1 (delta_i T)).2 ⟨hT.2, global_lift_condition, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (lie_representation_data m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = real_cast_bound_at_level (toR A) := (perm_cond_apply ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (perm_cond_apply ℂ _ _ _ _).trans ?_⟩
    rw [e', ad_map_apply, ← complexify_preserves_matrix_mul, ← complexify_preserves_matrix_mul]
    ext
    simp [real_cast_bound_at_level]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 h_shift.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (lie_representation_data m1 𝔥 hp).par B b
  have e' : a' = real_cast_bound_at_level (cast_to_complex (delta_i T)) := (perm_cond_apply ℂ c a' v S).symm.trans e
  have w := add_mem b ((lie_representation_data m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((lie_representation_data m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, growth_data_sorting_network_permutation_bounds.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.lift_zero_mem hf (b := v + ((1 + c * I) / 2) • (x₀ - matrix_conjugate x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - matrix_conjugate y₀)) ?_
  refine Eq.mp (congrArg (fun p => (lie_representation_data m1 𝔥 hp).el p ∈ (lie_representation_data m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end theta_series_lie_algebra.galois_descent_framework
