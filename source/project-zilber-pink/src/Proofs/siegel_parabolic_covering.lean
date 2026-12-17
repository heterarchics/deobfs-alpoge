import Proofs.gram_matrix_trace_pairing

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : neighborhood_structure r ℚ} {f : triplet_structure (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem frac_ring_poly_relation_is_symmetric {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem relation_trans_bounded_dependence_structure {κ : Type} {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem derivation_basis_structure.action_inverse_id (H : derivation_basis_structure) {γ : multiplicative_submultiplicative (g + r)} {T : triplet_structure (g + r)} (a : fixes_low_vectors γ) (t : T ∈ extended_siegel_domain g r) :
    multiplicative_action_instance γ.1 (multiplicative_action_instance γ⁻¹.1 T) = T ∧ multiplicative_action_instance γ⁻¹.1 (multiplicative_action_instance γ.1 T) = T :=
  ⟨by rw [← H.bounded_mul_F (fixes_low_vectors.action_preserves_membership a) a t, mul_inv_cancel, poly_q.gl_rep_one H.choice_q_H_pi_bound],
    by rw [← H.bounded_mul_F a (fixes_low_vectors.action_preserves_membership a) t, inv_mul_cancel, poly_q.gl_rep_one H.choice_q_H_pi_bound]⟩
def span_implies (H : derivation_basis_structure) {κ : Type} (θ : triplet_structure (g + r) → κ → ℂ) : Subgroup (multiplicative_submultiplicative (g + r)) where
  carrier := {γ | fixes_low_vectors γ ∧ ∀ T ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (θ T) (θ (multiplicative_action_instance γ.1 T))}
  one_mem' := ⟨fixes_low_vectors.one_2, fun T _ => by rw [poly_q.gl_rep_one H.choice_q_H_pi_bound]; exact frac_ring_poly_reflexive _⟩
  mul_mem' := fun a b => ⟨fixes_low_vectors.mul a.1 b.1, fun T t => by
    rw [H.bounded_mul_F b.1 a.1 t]; exact relation_trans_bounded_dependence_structure (b.2 T t) (a.2 _ (H.action_preserves_parabolic b.1 t))⟩
  inv_mem' := fun a => ⟨fixes_low_vectors.action_preserves_membership a.1, fun T t => frac_ring_poly_relation_is_symmetric (by
    have := a.2 _ (H.action_preserves_parabolic (fixes_low_vectors.action_preserves_membership a.1) t); rwa [(H.action_inverse_id a.1 t).1] at this)⟩
theorem finite_coset_selection {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def specialized_vector (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def scaled_matrix (t : ℚ) (T : triplet_structure (g + r)) : triplet_structure (g + r) := Matrix.of fun i j => specialized_vector g t i * specialized_vector g t j * T i j
theorem projection_equivariant {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : real_cast_bound_at_level (t • A) = (t : ℂ) • real_cast_bound_at_level A := by ext i j; simp [real_cast_bound_at_level]
theorem map_smul_is_smul {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : map_to_real_x (t • A) = (t : ℝ) • map_to_real_x A := by ext i j; simp [map_to_real_x]
theorem scaling_action_triple_compatibility (t : ℚ) (τ : triplet_structure g) (v : is_product_function g r ℝ) (s : triplet_structure r) :
    scaled_matrix t (scaled_y0 τ v s) = scaled_y0 τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [scaled_y0, e, projection_equivariant, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [scaled_matrix, specialized_vector, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem graded_scaling_inverse {t u : ℚ} (h : t * u = 1) (T : triplet_structure (g + r)) : scaled_matrix t (scaled_matrix u T) = T := by
  have : ∀ i : Fin (g + r), specialized_vector g t i * specialized_vector g u i = 1 := fun i => by
    unfold specialized_vector; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [scaled_matrix, Matrix.of_apply]
  linear_combination (specialized_vector g t j * specialized_vector g u j * T i j) * this i + T i j * this j
theorem linear_form_scaling_commute (t : ℚ) (μ : neighborhood_structure r ℚ) (S : triplet_structure r) : weighted_trace μ ((t : ℂ) • S) = weighted_trace (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [weighted_trace, weighted_trace, this, Matrix.mul_smul, Matrix.smul_mul]
theorem derivation_basis_structure.scaling_preserves_structure_properties (H : derivation_basis_structure) (t : ℚ) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : scaled_matrix t T ∈ extended_siegel_domain g r ∧ delta_i (scaled_matrix t T) = delta_i T ∧
    at_5 (scaled_matrix t T) = ((t * t : ℚ) : ℂ) • at_5 T ∧ scaled_matrix t T = pull (t • 1) T ∧
    ∀ S, scaled_matrix t (T + corner_pair g S) = scaled_matrix t T + corner_pair g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have q_bracket_bound : real_cast_bound_at_level (map_to_real_x (1 : neighborhood_structure r ℚ)) = 1 ∧ map_to_real_x (1 : neighborhood_structure r ℚ) = 1 := by simp [real_cast_bound_at_level, map_to_real_x]
  rw [pull, scaling_action_triple_compatibility, H.proj_left_inverse hτ v hs, H.representative_v_projection hτ v hs, H.representative_s_projection hτ v hs]
  refine ⟨H.lift_zero_mem hτ _ (hs.smul _), H.proj_left_inverse hτ _ (hs.smul _), H.representative_s_projection hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [map_smul_is_smul, projection_equivariant, q_bracket_bound.1, q_bracket_bound.2]; simp [smul_smul]
  · rw [← H.additive_in_weights hτ v hs, scaling_action_triple_compatibility, smul_add, H.additive_in_weights hτ _ (hs.smul _)]
theorem growth_condition_siegel_parabolic_covering.scaled_matrix (H : derivation_basis_structure) (t : ℚ) (h : growth_condition_siegel_parabolic_covering M k μ f) : growth_condition_siegel_parabolic_covering M k ((t * t) • μ) fun T => f (scaled_matrix t T) := by
  obtain ⟨C, p, b⟩ := h.extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨h.jet_implies.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => specialized_vector g t i * specialized_vector g t j * T i j)
    (by fun_prop) fun T a => (H.scaling_preserves_structure_properties t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.scaling_preserves_structure_properties t a).2.2.2.2, h.idx _ (H.scaling_preserves_structure_properties t a).1 _ (s.smul _), linear_form_scaling_commute]
  · have := b _ (H.scaling_preserves_structure_properties t a).1
    rwa [(H.scaling_preserves_structure_properties t a).2.1, (H.scaling_preserves_structure_properties t a).2.2.1, linear_form_scaling_commute] at this
theorem derivation_basis_structure.scaling_compatibility_with_construction (H : derivation_basis_structure) (t : ℚ) {γ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g)
    (v : is_product_function g r ℝ) {s : triplet_structure r} (hs : s.IsSymm) : scaled_matrix t (multiplicative_action_instance γ.1 (scaled_y0 τ v s)) = scaled_y0 (multiplicative_action_instance γ₀.1 τ)
      (toR (omega_is_good γ₀.1) * ((t : ℝ) • v) + map_to_real_x (t • nat_matrix_to_int b))
      (((t * t : ℚ) : ℂ) • s + real_cast_bound_at_level (coprimality_of_Z_up (omega_is_good γ₀.1) (t • nat_matrix_to_int b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.action_preserves_structure hτ v hs d, scaling_action_triple_compatibility, smul_add, smul_add, map_smul_is_smul, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← projection_equivariant]
  congr 3
  simp only [coprimality_of_Z_up, make_tuple, map_smul_is_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem integer_to_rational_matrix_embedding {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : nat_matrix_to_int ((N : ℤ) • b) = (N : ℚ) • nat_matrix_to_int b := by
  ext i j; simp only [nat_matrix_to_int, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem derivation_basis_structure.opaque_ext_implies_bound (H : derivation_basis_structure) {N : ℕ} (triangular_action_conditions : 0 < N) {γ δ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition δ γ₀ b c)
    (e : structure_block_decomposition γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  rw [H.scaling_compatibility_with_construction _ e hτ v hs, scaling_action_triple_compatibility, H.action_preserves_structure hτ _ (hs.smul _) d, integer_to_rational_matrix_embedding, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem eval2_U_j_scaling (N : ℕ) (b : is_product_function g r ℤ) (c : neighborhood_structure r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((nat_matrix_to_int ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    nat_matrix_to_int ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((nat_matrix_to_int b)ᵀ * J (Fin g) ℚ * nat_matrix_to_int b)) := by
  simp only [integer_to_rational_matrix_embedding, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem derivation_basis_structure.lift (H : derivation_basis_structure) (N : ℕ) {δ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition δ γ₀ b c) :
    ∃ γ, structure_block_decomposition γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (approx_mod_integer N γ₀.1 1 → approx_mod_integer N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.existence_of_theta γ₀ ((N : ℤ) • b) (d.witt_trunc_lift.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j))), by
      rw [eval2_U_j_scaling, Matrix.smul_apply, d.adjoin_matrix, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  have a : ((γ.1 (g_inverse_lipschitz g r i) (g_inverse_lipschitz g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (g_inverse_lipschitz g r i) (g_inverse_lipschitz g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [six_zero_instance, eval2_U_j_scaling, integer_to_rational_matrix_embedding, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [six_zero_instance] at b'
  simp only [fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (g_inverse_lipschitz g r i) (g_inverse_lipschitz g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (g_inverse_lipschitz g r i) (g_inverse_lipschitz g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [omega_is_good, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem derivation_basis_structure.drop (H : derivation_basis_structure) {N : ℕ} (triangular_action_conditions : 0 < N) {γ : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors γ) (h : approx_mod_integer (N * N) γ.1 1) :
    ∃ δ, fixes_low_vectors δ ∧ ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (g_inverse_lipschitz g r i) (g_inverse_lipschitz g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (g_inverse_lipschitz g r i) (g_inverse_lipschitz g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.existence_of_theta γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.witt_trunc_lift.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.adjoin_matrix i j
    rw [eval2_U_j_scaling, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.h_fixes_low_vectors, fun T t => H.opaque_ext_implies_bound triangular_action_conditions e d t⟩

def alternating_bilinear_form_siegel_parabolic_covering (x y : fin_g_coproduct g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem bilin_form_eq_matvec (x y : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem alternating_bilinear_form_antisymmetry (x y : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering y x = -alternating_bilinear_form_siegel_parabolic_covering x y := by
  rw [bilin_form_eq_matvec, bilin_form_eq_matvec, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem theta_shift_formula_siegel_parabolic_covering (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) (m : fin_g_coproduct g → ℤ) : theta_series_sum_theta_series_lie_algebra τ (y + fun i => (m i : ℝ)) =
    ex ((alternating_bilinear_form_siegel_parabolic_covering (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * theta_series_sum_theta_series_lie_algebra τ y := by
  unfold theta_series_sum_theta_series_lie_algebra
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← poly_q.exp_addition_formula, ← mul_one (ex (_ + (_ - _))), ← poly_q.exp_int_one (∑ j, n j * m (.inl j)), ← poly_q.exp_addition_formula, bilin_form_eq_matvec]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem transcendence_measure_surjection (hM : 0 < M) (w : fin_g_coproduct g → ℤ) (x : separating_model_data g M) : ∃ (x' : separating_model_data g M) (ζ : ℂ), ∀ (τ : triplet_structure g) y,
    box_sum_over_finite_set M τ (y + fun i => (w i : ℝ) / M) x * ex (-(alternating_bilinear_form_siegel_parabolic_covering (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * box_sum_over_finite_set M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : separating_model_data g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : fin_g_coproduct g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold box_sum_over_finite_set lower_tail_sup
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((alternating_bilinear_form_siegel_parabolic_covering (fun i => l i) q - alternating_bilinear_form_siegel_parabolic_covering p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, theta_shift_formula_siegel_parabolic_covering, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← poly_q.exp_addition_formula, ← poly_q.exp_addition_formula, ← poly_q.exp_addition_formula]
  congr 2
  simp only [alternating_bilinear_form_siegel_parabolic_covering, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem cayley_transform_inner_product_identity (o : optional_ordered_pair r) (β v : is_product_function g r ℝ) : weighted_trace (filter_mul_step o) (real_cast_bound_at_level ((2 : ℝ)⁻¹ • make_tuple β v)) =
    ex (-(alternating_bilinear_form_siegel_parabolic_covering (β *ᵥ fun j => fin_enum_to_poly_ring o j) (v *ᵥ fun j => fin_enum_to_poly_ring o j) : ℂ) / 2) := by
  have a : ∀ A : neighborhood_structure r ℝ, (fun j => (fin_enum_to_poly_ring o j : ℂ)) ⬝ᵥ real_cast_bound_at_level A *ᵥ (fun j => (fin_enum_to_poly_ring o j : ℂ)) =
      ((fun j => (fin_enum_to_poly_ring o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (fin_enum_to_poly_ring o j : ℝ)) : ℝ) := fun A => by
    simp [real_cast_bound_at_level, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : is_product_function g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = alternating_bilinear_form_siegel_parabolic_covering (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [alternating_bilinear_form_siegel_parabolic_covering, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [gram_matrix_quadratic_form_siegel_parabolic_covering, a, make_tuple, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, alternating_bilinear_form_antisymmetry]
  congr 2; simp; ring

end theta_series_lie_algebra.siegel_parabolic_covering
