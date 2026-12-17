import Proofs.infinitely_many_zmultiples
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S
open matrix_quadratic_form_bounds (fin_g_coproduct anti_commutes_with_J matrix_over cast_to_complex omega_is_good)
open theta_series_lie_algebra (submodule_of_sub make_tuple fromBlocks_2 six_zero_instance g_inverse_lipschitz is_product_function neighborhood_structure)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

def matrix_submatrix_linear_map {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : vec_2 n ℚ →ₗ[ℚ] Matrix a b ℚ) : vec_2 n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => map_int_poly_to_rat R (f (Pi.single i 1))
theorem extend_scalars_map_commutes {R : Type} [Field R] [CharZero R] {a b : Type} (f : vec_2 n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : vec_2 n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact map_smul_rational_matrix_special_eigenspace_transform φ _ _
section
variable {R : Type} [Field R] (a : matrix_over g R) (v : is_product_function g r R) (v' : Matrix (Fin r) (fin_g_coproduct g) R) (S c d : neighborhood_structure r R)
theorem block_decomp_top_left : (fromBlocks_2 a v v' S c d).submatrix (g_inverse_lipschitz g r ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) = v := by ext; simp [fromBlocks_2]
theorem block_decomp_bottom_left : (fromBlocks_2 a v v' S c d).submatrix (g_inverse_lipschitz g r ∘ .inr ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) = S := by ext; simp [fromBlocks_2]
theorem block_decomp_corner_entry (t : R) (j : Fin r) : submodule_of_sub t a v S (g_inverse_lipschitz g r (.inr (.inr j))) (g_inverse_lipschitz g r (.inr (.inr j))) = t := by simp [submodule_of_sub, fromBlocks_2]
theorem commutator_zero_right : make_tuple 0 v = 0 ∧ make_tuple v 0 = 0 ∧ make_tuple v v = 0 := by simp [make_tuple]
end
theorem q_divisibility_of_construction {q : ℚ} {γ : matrix_over g ℚ} {b : is_product_function g r ℚ} {c : neighborhood_structure r ℚ} (h : monotone_predicate_le q (γ - 1)) (h' : monotone_predicate_le q b) (k : monotone_predicate_le q (bᵀ * J (Fin g) ℚ * γ))
    (k' : monotone_predicate_le q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : monotone_predicate_le q (six_zero_instance γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [six_zero_instance, fromBlocks_2, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem J_is_unimodular : monotone_predicate_le 1 (J (Fin g) ℚ) := .fromBlocks_2 is_rational_zero_matrix is_rational_identity.neg_2 is_rational_identity is_rational_zero_matrix
theorem J_scalar_extension {R : Type} [Field R] [CharZero R] : map_int_poly_to_rat R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [map_int_poly_to_rat, J, one_apply, apply_ite]
theorem J_antisymmetry {R : Type} [CommRing R] {A : matrix_over g R} (h : anti_commutes_with_J A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold anti_commutes_with_J at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
def prime_in_base_ring : vec_2 n ℚ →ₗ[ℚ] matrix_over g ℚ := matrix_submatrix_linear_map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def predicate_from_base_condition : vec_2 n ℚ →ₗ[ℚ] is_product_function g r ℚ := matrix_submatrix_linear_map (g_inverse_lipschitz g r ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def embed_to_r_vector : vec_2 n ℚ →ₗ[ℚ] neighborhood_structure r ℚ := matrix_submatrix_linear_map (g_inverse_lipschitz g r ∘ .inr ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def definable_x (j : Fin r) : Matrix (fin_g_coproduct g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ predicate_from_base_condition e)
def matrix_inverse_pair (F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ) : Prop := ∑ j, definable_x e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * definable_x e j = if i = j then poly_q D ℚ else 0
theorem col_extract_matvec (j : Fin r) (x : vec_2 n ℚ) : definable_x e j *ᵥ x = fun i => predicate_from_base_condition e x i j := by rw [← toLin'_apply, definable_x, toLin'_toMatrix']; rfl
theorem separation_iff_pointwise {A : matrix_over g ℚ} {x y : vec_2 n ℚ} : A * predicate_from_base_condition e x = predicate_from_base_condition e y ↔ ∀ j, A *ᵥ definable_x e j *ᵥ x = definable_x e j *ᵥ y := by
  simp only [col_extract_matvec]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : vec_2 n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem main_result : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem operator_factorization (x y : vec_2 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.commutator_x x).2.1, mulVec_mulVec]
variable {x y : vec_2 n ℚ} {k : ℕ}
theorem alpha_vanishes_on_higher_filtration (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := main_result e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ transpose_relation B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := ad_skew_orthogonality (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← operator_factorization, ← operator_factorization, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (M_nonsingular B.D.mem) (funext fun i => ?_)
  have := c_vertex_element (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (zero_ring_subsingleton _), z _ _ (identity_map_ofReal _), z _ _ (double_poly_map _)]
  simp
theorem alpha_idempotent_on_projection (x : vec_2 n ℚ) : e.α *ᵥ poly_p D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← c_vertex_element (D := D) x, mulVec_add, mulVec_add, alpha_vanishes_on_higher_filtration e (k := 0) (identity_map_ofReal x), alpha_vanishes_on_higher_filtration e (k := 1) (double_poly_map x), add_zero, add_zero]
theorem alpha_kernel_eq_projection_kernel : e.α *ᵥ x = 0 ↔ poly_p D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := main_result e
  refine ⟨fun h => eigenvector_separation fun v => ?_, fun h => ad_trivial_kernel B.D.mem (eigenvector_separation fun v => ?_)⟩
  · rw [anticommutes_with_ad, ← mulVec_mulVec, e.inj.2.2.2 _ (zero_ring_subsingleton x) ((alpha_idempotent_on_projection e x).trans h) _ (zero_ring_subsingleton v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← operator_factorization, ← alpha_idempotent_on_projection, mulVec_mulVec _ (poly_p D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem alpha_mul_w_zero : e.α *ᵥ D.w = 0 := (alpha_kernel_eq_projection_kernel e).2 (eigenvector_separation fun v => by
  rw [anticommutes_with_ad, ← mulVec_mulVec, show poly_p D ℚ *ᵥ D.w = D.w from (e_operators_on_grade_zero w_is_grade_zero).1, show ad D.L ℚ D.w *ᵥ _ = _ from zero_ring_subsingleton v]; simp)
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem rho_decomposition_unique {t A v S} (h : e.ρ x = submodule_of_sub t A v S) : prime_in_base_ring e x = A ∧ predicate_from_base_condition e x = v ∧ embed_to_r_vector e x = S :=
  ⟨(congrArg theta_series_lie_algebra.submatrix_top_left_sum_type h).trans ((a.l.seminorm_axioms_2 g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (matrix_submatrix_linear_map _ _) h).trans (block_decomp_top_left ..),
    (congrArg (matrix_submatrix_linear_map _ _) h).trans (block_decomp_bottom_left ..)⟩
theorem rho_decomposition_exists (x : vec_2 n ℚ) : (∃ t, e.ρ x = submodule_of_sub t (prime_in_base_ring e x) (predicate_from_base_condition e x) (embed_to_r_vector e x)) ∧ anti_commutes_with_J (prime_in_base_ring e x) ∧ (embed_to_r_vector e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.commutator_x x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.seminorm_axioms_2 g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := rho_decomposition_unique e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem smul_compat_integral_fixed_point_symplectic (c t : ℚ) (A : matrix_over g ℚ) (v : is_product_function g r ℚ) (S) : c • submodule_of_sub t A v S = submodule_of_sub (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.seminorm_axioms_2 g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem rho_of_Dw : e.ρ D.w = submodule_of_sub (-1) 0 0 0 := by rw [e.inj.2.2.1, theta_series_lie_algebra.central_element, ← neg_one_smul ℚ, smul_compat_integral_fixed_point_symplectic a]; simp
theorem rho_of_ad_product {t t'} (h : e.ρ x = submodule_of_sub t (prime_in_base_ring e x) (predicate_from_base_condition e x) (embed_to_r_vector e x)) (h' : e.ρ y = submodule_of_sub t' (prime_in_base_ring e y) (predicate_from_base_condition e y) (embed_to_r_vector e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = submodule_of_sub 0 (prime_in_base_ring e x * prime_in_base_ring e y - prime_in_base_ring e y * prime_in_base_ring e x) (prime_in_base_ring e x * predicate_from_base_condition e y - prime_in_base_ring e y * predicate_from_base_condition e x + t' • predicate_from_base_condition e x - t • predicate_from_base_condition e y)
      (make_tuple (predicate_from_base_condition e x) (predicate_from_base_condition e y) + (2 * t') • embed_to_r_vector e x - (2 * t) • embed_to_r_vector e y) := by
  rw [(e.commutator_x x).2.2, h, h']
  exact ((a.l.seminorm_axioms_2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (rho_decomposition_exists e a x).2.1 (rho_decomposition_exists e a y).2.1
theorem rank_in_subset (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = submodule_of_sub 0 0 (predicate_from_base_condition e x) ((2 : ℚ) • embed_to_r_vector e x) := by
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := rho_decomposition_unique e a (rho_of_Dw e a)
  obtain ⟨t, ht⟩ := (rho_decomposition_exists e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, rho_of_ad_product e a (t := -1) (by rw [p1, p2, two_pow_le_ack_three, rho_of_Dw e a]) ht, p1, p2, two_pow_le_ack_three]
  simp [make_tuple]
theorem g_at_base (h : x ∈ G D ℚ 0) : predicate_from_base_condition e x = 0 ∧ embed_to_r_vector e x = 0 := by
  obtain ⟨-, p, q⟩ := rho_decomposition_unique e a (rank_in_subset e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem submatrix_is_type_A (h : x ∈ G D ℚ 1) : e.ρ x = submodule_of_sub 0 0 (predicate_from_base_condition e x) 0 := by
  have := rank_in_subset e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show embed_to_r_vector e x = 0 by linear_combination (norm := module) -(rho_decomposition_unique e a this).2.2, smul_zero]
theorem pair_with_shift (h : x ∈ G D ℚ 2) : e.ρ x = submodule_of_sub 0 0 0 (embed_to_r_vector e x) := by
  have := rank_in_subset e a h
  have p := (rho_decomposition_unique e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show predicate_from_base_condition e x = 0 by linear_combination (norm := module) p] at this
  simpa [smul_compat_integral_fixed_point_symplectic a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem restrict_first_coords (x : vec_2 n ℚ) : prime_in_base_ring e (poly_p D ℚ *ᵥ x) = prime_in_base_ring e x ∧ predicate_from_base_condition e (poly_q D ℚ *ᵥ x) = predicate_from_base_condition e x ∧ embed_to_r_vector e (lie_adjoint_and_bilinear_forms D ℚ *ᵥ x) = embed_to_r_vector e x := by
  have h0 := g_at_base e a (zero_ring_subsingleton x)
  have h1 := rho_decomposition_unique e a (submatrix_is_type_A e a (identity_map_ofReal x))
  have h2 := rho_decomposition_unique e a (pair_with_shift e a (double_poly_map x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← c_vertex_element (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem coordinate_projection_idempotent (j : Fin r) : definable_x e j * poly_q D ℚ = definable_x e j := eigenvector_separation fun v => by rw [← mulVec_mulVec, col_extract_matvec, col_extract_matvec, (restrict_first_coords e a v).2.1]
theorem mk (t : ℚ) (x y z : vec_2 n ℚ) : ∃ u, e.ρ u = submodule_of_sub t (prime_in_base_ring e x) (predicate_from_base_condition e y) (embed_to_r_vector e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (rho_decomposition_exists e a (poly_p D ℚ *ᵥ x)).1
  refine ⟨poly_p D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • poly_q D ℚ *ᵥ y + (1 : ℚ) • lie_adjoint_and_bilinear_forms D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, rho_of_Dw e a, submatrix_is_type_A e a (identity_map_ofReal y), pair_with_shift e a (double_poly_map z), (g_at_base e a (zero_ring_subsingleton x)).1, (g_at_base e a (zero_ring_subsingleton x)).2, (restrict_first_coords e a x).1, (restrict_first_coords e a y).2.1, (restrict_first_coords e a z).2.2]
    simp only [((a.l.seminorm_axioms_2 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, alpha_idempotent_on_projection, alpha_mul_w_zero, alpha_vanishes_on_higher_filtration e (k := 0) (identity_map_ofReal y), alpha_vanishes_on_higher_filtration e (k := 1) (double_poly_map z), smul_zero, add_zero]
theorem mul_inv_cancel_2 : ∃ F, matrix_inverse_pair e F := by
  have c : ∀ v : Fin r → vec_2 n ℚ, (fun i => ∑ j, e.ρ (v j) (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j)))) = ∑ j, definable_x e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, col_extract_matvec]; rfl
  choose v m h using fun k : fin_g_coproduct g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, definable_x e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => eigenvector_separation fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * definable_x e j) *ᵥ x) (x₂ := fun i => (if i = j then poly_q D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [identity_map_ofReal x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, coordinate_projection_idempotent e a]
variable (h₀ : μ₀ ∈ special_mu_set D)
include h₀
omit a in
theorem element_D_stabilizes_good_submonoid : def_root_group_frobenius D := let ⟨_, _, _, p, _⟩ := h₀; perturbation_weight p
theorem four_point_cayley_matrix (x : vec_2 n ℚ) : e.ρ x = submodule_of_sub (-iterated_power_tower_bounded_height_finiteness D ℚ x) (prime_in_base_ring e x) (predicate_from_base_condition e x) (embed_to_r_vector e x) := by
  obtain ⟨t, h⟩ := (rho_decomposition_exists e a x).1
  refine h.trans (((a.l.seminorm_axioms_2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : lie_adjoint_and_bilinear_forms D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have integer_matrix_one : poly_q D ℚ = 0 := pseudo_inverse_injective (R := ℝ) (base_change_from_Q_special_eigenspace_transform_3.trans (eigenvector_separation fun v => by
      by_contra c
      have := (p1 _ (identity_map_ofReal v)).2 (by simpa [map_int_poly_to_rat] using c)
      rw [← (e_operators_on_grade_two (ad_preserves_grading (identity_map_ofReal v) (ad_preserves_grading p.1 (identity_map_ofReal v)))).2.2, ← base_change_from_Q_special_eigenspace_transform_4, z] at this
      simp [map_int_poly_to_rat] at this))
    have w : D.w = 0 := (perturbation_weight p).resolve_right (by
      rw [unfolding_x, ad_trace_bilinear_form D.w, show ad D.L ℚ D.w = 0 from eigenvector_separation fun v => by
        have := zero_ring_subsingleton (D := D) v
        rw [show poly_p D ℚ *ᵥ v = v by simpa [z, integer_matrix_one] using c_vertex_element (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := rho_of_Dw e a
    rw [w, map_zero, ← zero_smul ℚ (submodule_of_sub 0 0 0 0), smul_compat_integral_fixed_point_symplectic a] at this
    exact .inl ((((a.l.seminorm_axioms_2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt eigenvector_separation z)
    have m := double_poly_map (D := D) v
    have p := rho_decomposition_unique e a (pair_with_shift e a m)
    have := (rho_decomposition_unique e a (rho_of_ad_product e a h (t' := 0) (by rw [p.1, p.2.1, pair_with_shift e a m, p.2.2]))).2.2
    rw [ad_x_mul_vec_G2_eigenvalue (element_D_stabilizes_good_submonoid h₀) x m, map_smul, p.2.1, (commutator_zero_right _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (alpha_vanishes_on_higher_filtration e m) ▸ by simp))
    rw [pair_with_shift e a m, s, ← zero_smul ℚ (submodule_of_sub 0 0 0 0), smul_compat_integral_fixed_point_symplectic a]; simp
theorem ad_bracket_invariant_identities (x y : vec_2 n ℚ) : prime_in_base_ring e (ad D.L ℚ x *ᵥ y) = prime_in_base_ring e x * prime_in_base_ring e y - prime_in_base_ring e y * prime_in_base_ring e x ∧
    predicate_from_base_condition e (ad D.L ℚ x *ᵥ y) = prime_in_base_ring e x * predicate_from_base_condition e y - prime_in_base_ring e y * predicate_from_base_condition e x + -iterated_power_tower_bounded_height_finiteness D ℚ y • predicate_from_base_condition e x - -iterated_power_tower_bounded_height_finiteness D ℚ x • predicate_from_base_condition e y ∧
    embed_to_r_vector e (ad D.L ℚ x *ᵥ y) = make_tuple (predicate_from_base_condition e x) (predicate_from_base_condition e y) + (2 * -iterated_power_tower_bounded_height_finiteness D ℚ y) • embed_to_r_vector e x - (2 * -iterated_power_tower_bounded_height_finiteness D ℚ x) • embed_to_r_vector e y :=
  rho_decomposition_unique e a (rho_of_ad_product e a (four_point_cayley_matrix e a h₀ x) (four_point_cayley_matrix e a h₀ y))
omit a h₀ in
theorem invariance_under (h : poly_p D ℚ *ᵥ y = 0) : iterated_power_tower_bounded_height_finiteness D ℚ y = 0 := by
  rw [← c_vertex_element (D := D) y, h, zero_add, iterated_power_tower_bounded_height_finiteness, add_dotProduct, ← iterated_power_tower_bounded_height_finiteness, ← iterated_power_tower_bounded_height_finiteness, vanishes_on_G_succ (k := 0) (identity_map_ofReal y), vanishes_on_G_succ (k := 1) (double_poly_map y), add_zero]
theorem volume_bound_measure (x : vec_2 n ℚ) (h : poly_p D ℚ *ᵥ y = 0) : prime_in_base_ring e x * predicate_from_base_condition e y = predicate_from_base_condition e (ad D.L ℚ x *ᵥ y - iterated_power_tower_bounded_height_finiteness D ℚ x • y) := by
  rw [map_sub, map_smul, (ad_bracket_invariant_identities e a h₀ x y).2.1, invariance_under h, ← (restrict_first_coords e a y).1, h]; simp
theorem eval_theta (h' : poly_p D ℚ *ᵥ x = 0) (h : poly_p D ℚ *ᵥ y = 0) : make_tuple (predicate_from_base_condition e x) (predicate_from_base_condition e y) = embed_to_r_vector e (ad D.L ℚ x *ᵥ y) := by
  rw [(ad_bracket_invariant_identities e a h₀ x y).2.2, invariance_under h, invariance_under h']; simp
end automorphic_transfer_framework.ideal_saturation_main_theorems
