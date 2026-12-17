import Proofs.matrix_span_traces
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def double_coset_image {G : Type} [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G) (y : indexed_function g ℤ) : Set (indexed_function g ℤ) :=
  (fun γ => kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem stab_closed_under_conjugation_by_group {G : Type} [Group G] {σ σ' : G →* multiplicative_submultiplicative g} {A : Set G} {y : indexed_function g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ double_coset_image σ σ' A y, kronecker_conjugation_matrix (σ γ) * z * kronecker_conjugation_matrix (σ' γ)⁻¹ ∈ double_coset_image σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, matrix_rep_mul_group_action_estimates, mul_assoc]
theorem y_in_stabilizer_set {G : Type} [Group G] {σ σ' : G →* multiplicative_submultiplicative g} {A : Set G} {y : indexed_function g ℤ} : y ∈ double_coset_image σ σ' A y :=
  ⟨1, one_mem _, by simp [matrix_rep_one_group_action_estimates]⟩
theorem power_ge_self {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem threshold_count (scaled_sum_in_span : subvariety_rank_equivalence) (cg : linear_independent_divisibility) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G)
    (y : indexed_function g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → shift_le_out B y → approx_condition_A σ A B → approx_condition_A σ' A B → compatible_tau_lie 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v →
    (N : ℝ) ≤ B → Stab (diophantine_approx_class (cast_to_complex τ) (cast_to_complex τ)) (double_coset_image σ σ' A y) → (∀ z ∈ span_of_integer_set (double_coset_image σ σ' A y), z * int_to_real_matrix v = int_to_real_matrix v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ double_coset_image σ σ' A y, p_adic_valuation_bound_spectral_decomposition_core l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, scaled_sum_in_span⟩ := scaled_sum_in_span g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := scaled_sum_in_span G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹) ⊆ double_coset_image σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : span_of_integer_set (Set.range fun i => kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹) = span_of_integer_set (double_coset_image σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (cast_image_submodule_extension LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (power_ge_self hB _)) (hN.trans (power_ge_self hB _))
    (fun i => bound_mono_real (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem representation_conjugation_identity (γ : multiplicative_submultiplicative g) (x : matrix_over g ℝ) : commutator_kronecker (conjugate_by_gamma_group_action_analytic_solution ℝ γ x) = int_to_real_matrix (kronecker_conjugation_matrix γ) * commutator_kronecker x * int_to_real_matrix (kronecker_conjugation_matrix γ⁻¹) := by
  rw [det_conjugation_exchange, mul_assoc, norm_mul_inv_eq_one, mul_one]
theorem integrality_preserved_under_int_cast {x : matrix_over g ℤ} (h : anti_commutes_with_J x) : anti_commutes_with_J (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have left_kernel_of_one_minus_eps : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, left_kernel_of_one_minus_eps, map_zero] at h
  exact h
theorem conjugate_minus_one_identity {G : Type} [Group G] (σ : G →* multiplicative_submultiplicative g) (γ T : G) :
    kronecker_conjugation_matrix (σ γ) * commutator_kronecker ((σ T).1 - 1) * kronecker_conjugation_matrix (σ γ)⁻¹ = commutator_kronecker ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [conjugation_commutes_with_embedding, mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2, map_mul, map_mul, map_inv]; rfl
theorem int_matrix_map_sub (γ : multiplicative_submultiplicative g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = coord_is_special ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem l_fixes_phi_v_u : orthogonal_complement_implies_valuation_condition := fun l1 _ scaled_sum_in_span sum_bounded_by_next_growth cg g => by
  obtain ⟨c, rr⟩ := threshold_count scaled_sum_in_span cg g
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := double_coset_image (ρ false) (ρ false) A (commutator_kronecker ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (span_of_integer_set Λ).comap (ad_linear_map_simultaneous_diagonalization_lie ℝ), conjugate_by_gamma_group_action_analytic_solution ℝ (ρ false γ) x ∈ (span_of_integer_set Λ).comap (ad_linear_map_simultaneous_diagonalization_lie ℝ) := fun γ x hx => by
    change commutator_kronecker (_ : matrix_over g ℝ) ∈ span_of_integer_set Λ
    rw [representation_conjugation_identity]; exact conjugation_preserves_span (stab_closed_under_conjugation_by_group (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (cast_image_submodule_extension _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, integrality_preserved_under_int_cast h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ => ⟨m, m1, double_poly_map, fun l hl => ad_J_is_idempotent_cubed l ?_⟩
  · obtain ⟨Z, integer_matrix_one, total_scale⟩ := F.split false
    have m := cast_mem_image hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [conjugate_minus_one_identity, det_commutes_with_real_cast, int_matrix_map_sub] at m ⊢
    have := total_scale _ hU s hs _ m
    have e := integer_matrix_one (γ * T * γ⁻¹)
    have e' := gamma_matrix_norm_inverse_left (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [bracket_expand, ← polar_comm_x]
    change commutator_kronecker (_ : matrix_over g ℝ) ∈ span_of_integer_set Λ at this
    convert this using 2
    unfold conjugate_by_gamma_group_action_analytic_solution at e
    generalize coord_is_special ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize coord_is_special ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (sum_bounded_by_next_growth 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change commutator_kronecker (_ : matrix_over g ℝ) ∈ span_of_integer_set Λ
    rw [← det_commutes_with_real_cast]; exact cast_mem_image y_in_stabilizer_set
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := integrality_preserved_under_int_cast h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := zero_from_trace_condition a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * neg_j_times_tau (s false) * xᵀᵀ * 1 = 0 := by
        unfold anti_commutes_with_J at k
        rw [transpose_transpose, neg_j_times_tau]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * cast_to_complex (s false) * h2'
          - k * cast_to_complex (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [conjugate_minus_one_identity] using hl γ

def exists_skew_eigenspace (l : ℕ) (v : indexed_function g ℤ) : Subgroup (multiplicative_submultiplicative g) where
  carrier := {δ | p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix δ * v - v * kronecker_conjugation_matrix δ)}
  one_mem' := fun a b => by simp [matrix_rep_one_group_action_estimates]
  mul_mem' {a b} ha hb := by
    change p_adic_valuation_bound_spectral_decomposition_core l _
    convert frechet_deriv_add (det_divisible_right_mul (kronecker_conjugation_matrix a) hb) (det_divisible_left_mul ha (kronecker_conjugation_matrix b)) using 1
    rw [matrix_rep_mul_group_action_estimates]; noncomm_ring
  inv_mem' {a} ha := by
    change p_adic_valuation_bound_spectral_decomposition_core l _
    convert frechet_deriv_neg (det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix a⁻¹) ha) (kronecker_conjugation_matrix a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) matrix_rep_inv_left a * v * kronecker_conjugation_matrix a⁻¹ - kronecker_conjugation_matrix a⁻¹ * v * matrix_rep_inv_right a

section
variable {G : Type} [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) (A : Set G)
def pair_representation_set : Set (multiplicative_submultiplicative g × multiplicative_submultiplicative g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def stabilizer_of_pair_set : Set (indexed_function g ℤ) := double_coset_image (MonoidHom.fst (multiplicative_submultiplicative g) (multiplicative_submultiplicative g)) (MonoidHom.snd _ _) (pair_representation_set ρ A) 1
variable {ρ A}
theorem commute_fst_snd_on_stability (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ stabilizer_of_pair_set ρ A, kronecker_conjugation_matrix (ρ j γ) * y * kronecker_conjugation_matrix (ρ false γ)⁻¹ ∈ stabilizer_of_pair_set ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (pair_representation_set ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (pair_representation_set ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := stab_closed_under_conjugation_by_group (σ := MonoidHom.fst (multiplicative_submultiplicative g) (multiplicative_submultiplicative g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem pair_stabilizer_induction {P : indexed_function g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ stabilizer_of_pair_set ρ A, P y → P (kronecker_conjugation_matrix (ρ j a) * y * kronecker_conjugation_matrix (ρ false a)⁻¹)) : ∀ y ∈ stabilizer_of_pair_set ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, matrix_rep_one_group_action_estimates, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, matrix_rep_mul_group_action_estimates,
      mul_assoc] at this ⊢
    exact this
theorem commute_mod_lift {l : ℕ} {v v' : indexed_function g ℤ}
    (hl : ∀ γ, p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ stabilizer_of_pair_set ρ A, p_adic_valuation_bound_spectral_decomposition_core l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, matrix_rep_one_group_action_estimates, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ exists_skew_eigenspace l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := det_divisible_sub (hl γ) (det_divisible_left_mul h1 (kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := pair_stabilizer_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = kronecker_conjugation_matrix δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ exists_skew_eigenspace l v)
    ⟨1, matrix_rep_one_group_action_estimates.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem height_one_real : bounded_communicator_or_core_implication := fun l1 _ scaled_sum_in_span sum_bounded_by_next_growth cg A_factorial_bound g => by
  obtain ⟨c, rr⟩ := threshold_count scaled_sum_in_span cg g
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := commute_fst_snd_on_stability (ρ := ρ) gen
  have block_extract_lower_right : Stab (diophantine_approx_class (cast_to_complex b) (cast_to_complex b)) (stabilizer_of_pair_set ρ A) := cast_image_submodule_extension _ _ (pair_stabilizer_induction
    (by rw [cast_one_2, bracket_expand, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((A_factorial_bound g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have at_5 : Stab (diophantine_approx_class (cast_to_complex (s false)) (cast_to_complex (s false))) (stabilizer_of_pair_set ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (block_extract_lower_right y hy)
    rwa [bracket_sub_bilinear, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : approx_condition_A (MonoidHom.fst (multiplicative_submultiplicative g) (multiplicative_submultiplicative g)) (pair_representation_set ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : approx_condition_A (MonoidHom.snd (multiplicative_submultiplicative g) (multiplicative_submultiplicative g)) (pair_representation_set ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (bound_mono_real norm_bound_identity (by linarith)) s1 s2 hn hp hN at_5).imp
    (fun h => ⟨cast_to_complex (s true) - cast_to_complex (s false), sub_preserves_isotropic ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (torus_param_injective_on_commuting l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ => ⟨m, m1, double_poly_map, fun l v' hl => ad_J_is_idempotent_cubed l (commute_mod_lift hl)⟩
  · refine (sum_bounded_by_next_growth 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [representation_conjugation_identity]
    refine conjugation_preserves_span (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (cast_mem_image y_in_stabilizer_set)
    rwa [cast_one_2, bracket_expand, mul_one, one_mul, ← polar_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end matrix_quadratic_form_bounds.number_theoretic_transfer.G
