import Proofs.triangular_lie_ideal
import Proofs.group_action_estimates
import Proofs.lie_subalgebra_normalizer_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev matrix_map_K_to_C (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem linear_map_rat_smul (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem linear_map_mul_left [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (matrix_map_K_to_C K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, linear_map_rat_smul]
omit [CharZero K] in
theorem linear_map_mul_right [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * matrix_map_K_to_C K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), linear_map_rat_smul, mul_comm (A _ _)]
omit [CharZero K] in
theorem linear_map_sub_lie_subalgebra_constructions_and_rational_maps (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem linear_map_add (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem linear_map_smul_cast (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • matrix_map_K_to_C K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, linear_map_rat_smul, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem matrix_cast_mul [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : matrix_map_K_to_C K (A * B) = matrix_map_K_to_C K A * matrix_map_K_to_C K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem map_sub_matrix_lie_subalgebra_constructions_and_rational_maps (A B : Matrix m n ℚ) : matrix_map_K_to_C K (A - B) = matrix_map_K_to_C K A - matrix_map_K_to_C K B := by ext; simp
omit [Algebra ℚ K] in
theorem map_add_matrix (A B : Matrix m n ℚ) : matrix_map_K_to_C K (A + B) = matrix_map_K_to_C K A + matrix_map_K_to_C K B := by ext; simp
omit [Algebra ℚ K] in
theorem map_smul_matrix (c : ℚ) (A : Matrix m n ℚ) : matrix_map_K_to_C K (c • A) = (c : K) • matrix_map_K_to_C K A := by ext; simp
omit [Algebra ℚ K] in
theorem map_injective_matrix {A B : Matrix m n ℚ} (h : matrix_map_K_to_C K A = matrix_map_K_to_C K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem map_zero_matrix : matrix_map_K_to_C K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem map_one_matrix_lie_subalgebra_constructions_and_rational_maps [DecidableEq n] : matrix_map_K_to_C K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem map_all_ones_matrix (G : ℕ) : matrix_map_K_to_C K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem map_perm_matrix {G : ℕ} (γ : multiplicative_submultiplicative G) : matrix_map_K_to_C K (coord_is_special ℚ γ) = coord_is_special K γ := by ext; simp [coord_is_special]
omit [CharZero K] [Algebra ℚ K] in
theorem map_mem_extension {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : matrix_map_K_to_C K A ∈ extend_scalars_submodule_theta_series_lie_algebra K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem linear_map_preserves_extension {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (matrix_map_K_to_C K A) ∈ V) : ∀ Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem mem_extension_iff_map [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := linear_map_smul_cast l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [linear_map_add]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • matrix_map_K_to_C K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (map_mem_extension (h _))
theorem exists_q_linear_form (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem mem_extension_implies_mem [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : matrix_map_K_to_C K A ∈ extend_scalars_submodule_theta_series_lie_algebra K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := exists_q_linear_form K
  have e := linear_map_smul_cast l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ mem_extension_iff_map.1 h l
omit [Algebra ℚ K] in
theorem commutator_preserves_extension [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U, ∀ Z ∈ extend_scalars_submodule_theta_series_lie_algebra K V, Y * Z - Z * Y ∈ extend_scalars_submodule_theta_series_lie_algebra K W := fun Y hY Z one_point_weighted_sum_probabilistic_independence_bounds =>
  linear_map_preserves_extension (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    linear_map_preserves_extension (LinearMap.mulLeft K (matrix_map_K_to_C K A) - LinearMap.mulRight K (matrix_map_K_to_C K A)) _ (fun B hB => by
      have := map_mem_extension (K := K) (h A hA B hB)
      rwa [map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, matrix_cast_mul, matrix_cast_mul] at this) Z one_point_weighted_sum_probabilistic_independence_bounds) Y hY
omit [CharZero K] in
theorem map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_2 {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : multiplicative_submultiplicative G) (Y : matrix_over G K) : (conjugate_by_gamma_group_action_analytic_solution K γ Y).map l = conjugate_by_gamma_group_action_analytic_solution ℚ γ (Y.map l) := by
  rw [conjugate_by_gamma_group_action_analytic_solution, ← map_perm_matrix (K := K) γ, ← map_perm_matrix (K := K) γ⁻¹, linear_map_mul_right, linear_map_mul_left]; rfl
omit [Algebra ℚ K] in
theorem map_commutes_with_group_rep {G : ℕ} (γ : multiplicative_submultiplicative G) (A : matrix_over G ℚ) : matrix_map_K_to_C K (conjugate_by_gamma_group_action_analytic_solution ℚ γ A) = conjugate_by_gamma_group_action_analytic_solution K γ (matrix_map_K_to_C K A) := by
  rw [conjugate_by_gamma_group_action_analytic_solution, matrix_cast_mul, matrix_cast_mul, map_perm_matrix, map_perm_matrix]; rfl
end span
theorem real_matrix_lifts_to_complex {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    real_cast_bound_at_level Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U ↔ Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := by
  simp only [mem_extension_iff_map]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def lie_subalgebra_of_predicate {G : ℕ} (P : matrix_over G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem ad_real_span_closure {G : ℕ} {𝔩 : Lie G} {a b : matrix_over G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem normalizer_iff_bracket_in_subalgebra {G : ℕ} {𝔩 : Lie G} {a : matrix_over G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def approx_star {G : ℕ} (A : matrix_over G ℚ) (𝔪 : Lie G) : Lie G := lie_subalgebra_of_predicate (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨ad_real_span_closure h.1 k.1, by convert add_mem (ad_real_span_closure h.2 k.1) (ad_real_span_closure h.1 k.2) using 1; noncomm_ring⟩
theorem star_mem_x {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : matrix_over G ℚ} {𝔪 : Lie G} {Y : matrix_over G K}
    (h : Y ∈ extend_scalars_submodule_theta_series_lie_algebra K 𝔪.toSubmodule) (k : matrix_map_K_to_C K A * Y - Y * matrix_map_K_to_C K A ∈ extend_scalars_submodule_theta_series_lie_algebra K 𝔪.toSubmodule) : Y ∈ extend_scalars_submodule_theta_series_lie_algebra K (approx_star A 𝔪).toSubmodule :=
  mem_extension_iff_map.2 fun l => ⟨mem_extension_iff_map.1 h l, by
    have := mem_extension_iff_map.1 k l
    rwa [linear_map_sub_lie_subalgebra_constructions_and_rational_maps, linear_map_mul_left, linear_map_mul_right] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem conjugation_map_additive (γ : multiplicative_submultiplicative G) (x y : matrix_over G R) : conjugate_by_gamma_group_action_analytic_solution R γ (x + y) = conjugate_by_gamma_group_action_analytic_solution R γ x + conjugate_by_gamma_group_action_analytic_solution R γ y := by
  simp only [conjugate_by_gamma_group_action_analytic_solution]; noncomm_ring
theorem conjugation_map_smul (γ : multiplicative_submultiplicative G) (c : R) (x : matrix_over G R) : conjugate_by_gamma_group_action_analytic_solution R γ (c • x) = c • conjugate_by_gamma_group_action_analytic_solution R γ x := by simp [conjugate_by_gamma_group_action_analytic_solution]
theorem conjugation_map_zero (γ : multiplicative_submultiplicative G) : conjugate_by_gamma_group_action_analytic_solution R γ (0 : matrix_over G R) = 0 := by simp [conjugate_by_gamma_group_action_analytic_solution]
theorem conjugation_map_preserves_bracket (γ : multiplicative_submultiplicative G) (x y : matrix_over G R) :
    conjugate_by_gamma_group_action_analytic_solution R γ (x * y - y * x) = conjugate_by_gamma_group_action_analytic_solution R γ x * conjugate_by_gamma_group_action_analytic_solution R γ y - conjugate_by_gamma_group_action_analytic_solution R γ y * conjugate_by_gamma_group_action_analytic_solution R γ x := by rw [group_action_sub, group_action_mul_linear, group_action_mul_linear]
theorem property_closed_under_add {x y : matrix_over G R} (h : anti_commutes_with_J x) (k : anti_commutes_with_J y) : anti_commutes_with_J (x + y) := by
  simp only [anti_commutes_with_J, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem property_closed_under_smul_lie_subalgebra_constructions_and_rational_maps (c : R) {x : matrix_over G R} (h : anti_commutes_with_J x) : anti_commutes_with_J (c • x) := by
  simp only [anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem zero_is_central : anti_commutes_with_J (0 : matrix_over G R) := by simp [anti_commutes_with_J]
end
def intersection_of_conjugated_subalgebras {G : ℕ} {ι : Type} (σ : ι → multiplicative_submultiplicative G) (𝔩 : Lie G) : Lie G := lie_subalgebra_of_predicate (fun A => ∀ i, conjugate_by_gamma_group_action_analytic_solution ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [conjugation_map_zero]; exact zero_mem _) (fun a b h k i => by rw [conjugation_map_additive]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [conjugation_map_smul]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [conjugation_map_preserves_bracket]; exact ad_real_span_closure (h i) (k i)
theorem conjugate_subalgebra_exists {G : ℕ} {α : multiplicative_submultiplicative G} {𝔩 coset_elem : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ conjugate_by_gamma_group_action_analytic_solution ℚ α A ∈ coset_elem) : matrix_quadratic_form_bounds.compatible_data (omega_is_good α.1) 𝔩 coset_elem := fun A => by
  rw [h A, show (omega_is_good α.1)⁻¹ = coord_is_special ℚ α⁻¹ from norm_inv_eq_inv_norm α]; rfl
theorem exists_equivariant_conjugate {G : ℕ} (α : multiplicative_submultiplicative G) (𝔩 : Lie G) : ∃ coset_elem, matrix_quadratic_form_bounds.compatible_data (omega_is_good α.1) 𝔩 coset_elem :=
  ⟨intersection_of_conjugated_subalgebras (fun _ : Unit => α⁻¹) 𝔩, conjugate_subalgebra_exists fun A => ⟨fun h _ => by rwa [group_action_inv_right], fun h => by
    have := h (); rwa [group_action_inv_right] at this⟩⟩
theorem membership_equiv_under_lie_correspondence {G : ℕ} {α : multiplicative_submultiplicative G} {𝔩 coset_elem : Lie G} (h : matrix_quadratic_form_bounds.compatible_data (omega_is_good α.1) 𝔩 coset_elem) (Y : matrix_over G ℂ) :
    Y ∈ theta_series_lie_algebra.cons_bit 𝔩 ↔ conjugate_by_gamma_group_action_analytic_solution ℂ α Y ∈ theta_series_lie_algebra.cons_bit coset_elem :=
  (mem_extension_iff_map (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_2]; exact mem_lie_iff_algebra_map h _)
    (mem_extension_iff_map (U := coset_elem.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def indicator_vec (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def imag_det_def : matrix_over (g + r) R := diagonal (Sum.elim (indicator_vec g r R) 0)
def pp : matrix_over (g + r) R := diagonal (Sum.elim 0 (indicator_vec g r R))
theorem square_det_equals_det (i : Fin (g + r)) : indicator_vec g r R i * indicator_vec g r R i = indicator_vec g r R i := by
  induction i using Fin.addCases <;> simp [indicator_vec]
theorem left_diag_idempotent_mul : imag_det_def g r R * imag_det_def g r R = imag_det_def g r R := by
  rw [imag_det_def, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [square_det_equals_det]
theorem p_composition_eq_inter : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [square_det_equals_det]
theorem right_diag_times_left_diag_zero : pp g r R * imag_det_def g r R = 0 := by
  rw [pp, imag_det_def, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem left_diag_times_right_diag_zero : imag_det_def g r R * pp g r R = 0 := by
  rw [pp, imag_det_def, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem left_diag_symmetric : (imag_det_def g r R)ᵀ = imag_det_def g r R := diagonal_transpose _
theorem right_diag_symmetric : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem J_commutes_left_right_diag : J (Fin (g + r)) R * imag_det_def g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [imag_det_def, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem J_commutes_right_left_diag : J (Fin (g + r)) R * pp g r R = imag_det_def g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [imag_det_def, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem eigenvector_iff_diag_eigenvalue {A : matrix_over (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * imag_det_def g r R = c • imag_det_def g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [imag_det_def, indicator_vec, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [imag_det_def, indicator_vec, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [imag_det_def, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [imag_det_def, indicator_vec, low, diagonal_apply, e] using this
def good_data (c : R) (A : matrix_over (g + r) R) : Prop := anti_commutes_with_J A ∧ A * imag_det_def g r R = c • imag_det_def g r R
theorem good_data.p {c : R} {A : matrix_over (g + r) R} (h : good_data c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := J_commutes_right_left_diag g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, left_diag_symmetric] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • imag_det_def g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold anti_commutes_with_J at h1
  generalize c • pp g r R = P at *
  generalize c • imag_det_def g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * imag_det_def g r R * h1 + j * h2 * j
theorem good_data.sub_2 {c d : R} {A B : matrix_over (g + r) R} (h : good_data c A) (k : good_data d B) : good_data (c - d) (A - B) :=
  ⟨sub_preserves_isotropic h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem good_data.add {c d : R} {A B : matrix_over (g + r) R} (h : good_data c A) (k : good_data d B) : good_data (c + d) (A + B) :=
  ⟨property_closed_under_add h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem good_data.smul {c : R} {A : matrix_over (g + r) R} (h : good_data c A) (d : R) : good_data (d * c) (d • A) :=
  ⟨property_closed_under_smul_lie_subalgebra_constructions_and_rational_maps d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem good_data.commutator_x {c d : R} {A B : matrix_over (g + r) R} (h : good_data c A) (k : good_data d B) : good_data 0 (A * B - B * A) :=
  ⟨commutator_of_antisymmetric h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem congruent_zero : good_data (0 : R) (0 : matrix_over (g + r) R) := ⟨zero_is_central, by simp⟩
theorem ideal_map_x {S : Type} [CommRing S] (f : R →+* S) : (imag_det_def g r R).map f = imag_det_def g r S := by
  rw [imag_det_def, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [indicator_vec]
  · simp
theorem ideal_pp_map {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [indicator_vec]
theorem unit_iff_mul {γ : multiplicative_submultiplicative (g + r)} : fixes_low_vectors γ ↔ γ.1 * imag_det_def g r ℤ = imag_det_def g r ℤ := by
  have := eigenvector_iff_diag_eigenvalue (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem unit_mul_R {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : coord_is_special R γ * imag_det_def g r R = imag_det_def g r R := by
  have := congrArg (fun M : matrix_over (g + r) ℤ => M.map (Int.castRingHom R)) (unit_iff_mul.1 h)
  simp only [Matrix.map_mul, ideal_map_x] at this
  exact this
theorem units_mul {γ δ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) (k : fixes_low_vectors δ) : fixes_low_vectors (γ * δ) :=
  unit_iff_mul.2 (by rw [Submonoid.coe_mul, mul_assoc, unit_iff_mul.1 k, unit_iff_mul.1 h])
theorem units_inv {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : fixes_low_vectors γ⁻¹ :=
  unit_iff_mul.2 (by linear_combination (norm := noncomm_ring) mul_inv_cancel_left_2 γ * imag_det_def g r ℤ - (γ⁻¹).1 * unit_iff_mul.1 h)
theorem identity_satisfies_galois_action_height_bounds : fixes_low_vectors (1 : multiplicative_submultiplicative (g + r)) := unit_iff_mul.2 (one_mul _)
theorem unit_mul_pp {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : pp g r R * coord_is_special R γ = pp g r R := by
  have h1 := gamma_preserves_j_form (R := R) γ
  have h2 := congrArg transpose (unit_mul_R (R := R) h)
  have h3 := J_commutes_right_left_diag g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, left_diag_symmetric] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize coord_is_special R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * imag_det_def g r R * h1
    + j * h2 * j * a
theorem good_data.local_data_structure_p_adic_valuation_galois_2 {c : R} {A : matrix_over (g + r) R} (h : good_data c A) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : good_data c (conjugate_by_gamma_group_action_analytic_solution R γ A) :=
  ⟨action_preserves_isotropic _ _ h.1, by rw [conjugate_by_gamma_group_action_analytic_solution, mul_assoc, unit_mul_R (units_inv k), mul_assoc, h.2, mul_smul_comm, unit_mul_R k]⟩
theorem sub_lie_subalgebra_constructions_and_rational_maps (A B : matrix_over (g + r) R) : submatrix_top_left_sum_type (A - B) = submatrix_top_left_sum_type A - submatrix_top_left_sum_type B := rfl
theorem add_lie_subalgebra_constructions_and_rational_maps (A B : matrix_over (g + r) R) : submatrix_top_left_sum_type (A + B) = submatrix_top_left_sum_type A + submatrix_top_left_sum_type B := rfl
theorem map_smul_lie_subalgebra_constructions_and_rational_maps (c : R) (A : matrix_over (g + r) R) : submatrix_top_left_sum_type (c • A) = c • submatrix_top_left_sum_type A := rfl
theorem truncation_preserves_one : submatrix_top_left_sum_type (1 : matrix_over (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem block_mul_decomposition {A B X Y : matrix_over (g + r) R} (h : A * imag_det_def g r R = imag_det_def g r R * X) (k : pp g r R * B = Y * pp g r R) :
    submatrix_top_left_sum_type (A * B) = submatrix_top_left_sum_type A * submatrix_top_left_sum_type B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [imag_det_def, indicator_vec] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, indicator_vec] using this
  simp [submatrix_top_left_sum_type, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem map_mul_of_scalar {c d : R} {A B : matrix_over (g + r) R} (h : good_data c A) (k : good_data d B) : submatrix_top_left_sum_type (A * B) = submatrix_top_left_sum_type A * submatrix_top_left_sum_type B :=
  block_mul_decomposition (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem decomposition_when_map_zero {c : R} {A : matrix_over (g + r) R} (h : good_data c A) (k : submatrix_top_left_sum_type A = 0) :
    A = A * pp g r R + imag_det_def g r R * A - imag_det_def g r R * A * pp g r R := by
  have e : (1 - pp g r R - imag_det_def g r R) * A * (1 - pp g r R - imag_det_def g r R) = 0 := by
    rw [pp, imag_det_def, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [indicator_vec]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : imag_det_def g r R * (A * imag_det_def g r R) = A * imag_det_def g r R := by rw [h.2, mul_smul_comm, left_diag_idempotent_mul]
  have a2 : pp g r R * (A * imag_det_def g r R) = 0 := by rw [h.2, mul_smul_comm, right_diag_times_left_diag_zero, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, p_composition_eq_inter]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem map_compatible_with_action {c : R} {A : matrix_over (g + r) R} (h : good_data c A) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) {γ₀ : multiplicative_submultiplicative g} (e : γ₀.1 = submatrix_top_left_sum_type γ.1) :
    submatrix_top_left_sum_type (conjugate_by_gamma_group_action_analytic_solution R γ A) = conjugate_by_gamma_group_action_analytic_solution R γ₀ (submatrix_top_left_sum_type A) := by
  have e1 : coord_is_special R γ₀ = submatrix_top_left_sum_type (coord_is_special R γ) := by rw [coord_is_special, e]; rfl
  have h1 : submatrix_top_left_sum_type (conjugate_by_gamma_group_action_analytic_solution R γ A * coord_is_special R γ) = submatrix_top_left_sum_type (conjugate_by_gamma_group_action_analytic_solution R γ A) * coord_is_special R γ₀ :=
    e1 ▸ block_mul_decomposition (X := c • 1) (Y := 1) (by simp [(h.local_data_structure_p_adic_valuation_galois_2 k).2]) (by simp [unit_mul_pp k])
  have h2 : submatrix_top_left_sum_type (coord_is_special R γ * A) = coord_is_special R γ₀ * submatrix_top_left_sum_type A :=
    e1 ▸ block_mul_decomposition (X := 1) (Y := -(c • 1)) (by simp [unit_mul_R k]) (by simp [h.p])
  have h3 : conjugate_by_gamma_group_action_analytic_solution R γ A * coord_is_special R γ = coord_is_special R γ * A := by rw [conjugate_by_gamma_group_action_analytic_solution, mul_assoc, gamma_matrix_norm_inverse_left, mul_one]
  rw [h3, h2] at h1
  generalize submatrix_top_left_sum_type (conjugate_by_gamma_group_action_analytic_solution R γ A) = X at *
  rw [conjugate_by_gamma_group_action_analytic_solution, h1, mul_assoc, gamma_matrix_norm_inverse_right, mul_one]
end par
theorem iff_decomposition {A : matrix_over (g + r) ℚ} : is_block_upper_triangular A ↔ ∃ c, good_data c A := by simp only [is_block_upper_triangular, good_data, eigenvector_iff_diag_eigenvalue, exists_and_left]

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
