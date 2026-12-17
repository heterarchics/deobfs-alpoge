import Proofs.galois_degree_bounds
import Proofs.equivariant_height_growth

namespace matrix_quadratic_forms_2.height_approximation_main.dual_height_comparison

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Module

open private shimura_data_matrix_quadratic_forms.evaluation_of_sl2_at_point from Proofs.galois_degree_bounds

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {add_subgroup_rational : AddSubgroup (pair_of_rational_vectors (Fin g))}
  {F F' : V (Fin g) → ℂ}

theorem power_preserves {q : ℕ} (h : is_periodic_function_matrix_quadratic_forms Ω add_subgroup_rational q F) (n : ℕ) : is_periodic_function_matrix_quadratic_forms Ω add_subgroup_rational (n * q) (F ^ n) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => 1, differentiable_const 1, fun x => ?_⟩, fun l _ => funext fun x => ?_⟩
    · simp [approximation_hypotheses_valuation_definitions.ex_zero]
    · simp [sqrt_eight_lambda_eta, approximation_hypotheses_valuation_definitions.ex_zero]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem algebraic_independence_scalar_mult {q : ℕ} (h : is_periodic_function_matrix_quadratic_forms Ω add_subgroup_rational q F) (c : ℂ) :
    is_periodic_function_matrix_quadratic_forms Ω add_subgroup_rational q fun a => c * F a :=
  (eigenvalue_eigenspace_submodule Ω add_subgroup_rational q).smul_mem c h

theorem ring_aut_power_relation {σ : RingAut ℂ} {u : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ add_subgroup_rational)} (c : conjugation_compatibility_matrix_quadratic_forms σ u F F')
    (n : ℕ) : conjugation_compatibility_matrix_quadratic_forms σ u (F ^ n) (F' ^ n) := fun a =>
  (c a).imp fun _ h => ⟨h.1, fun a' e => by rw [Pi.pow_apply, map_pow, h.2 a' e, Pi.pow_apply]⟩

theorem eigenvalue_implies_algebraic (H : Subgroup (RingAut ℂ)) {L : Type} [Field L] (i : L →+* ℂ)
    (fix : ∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) {ι : Type} (v : ι → ℂ)
    (h : ∀ σ ∈ H, ∃ μ : ℂ, ∀ t, σ (v t) = μ * v t) : ∃ y, residue_pair_def i y v := by
  by_cases z : ∀ t, v t = 0
  · exact ⟨0, 1, one_ne_zero, funext fun t => by simp [z t]⟩
  obtain ⟨t₀, h₀⟩ := not_forall.1 z
  have mem (t : ι) : v t / v t₀ ∈ i.range := fix _ fun σ hσ => by
    obtain ⟨μ, hμ⟩ := h σ hσ
    have μ₀ : μ ≠ 0 := by
      rintro rfl
      exact h₀ ((map_eq_zero σ).1 (by rw [hμ, zero_mul]))
    rw [map_div₀, hμ, hμ, mul_div_mul_left _ _ μ₀]
  choose y hy using mem
  refine ⟨y, v t₀, h₀, funext fun t => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

theorem subgroup_eigenvalue_algebraicity (hΓ : Γ.index ≠ 0) (K : Subgroup Γ) (hK : K.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), ∀ {ι : Type} (v : ι → ℂ),
      (∀ σ ∈ K, ∃ μ : ℂ, ∀ t, σ.1 (v t) = μ * v t) → ∃ y, residue_pair_def i y v := by
  have : (K.map Γ.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK hΓ⟩
  obtain ⟨L, hL, hN, -, i, -, fix, -⟩ :=
    normal_subgroup_galois_extension (K.map Γ.subtype).normalCore Subgroup.FiniteIndex.index_ne_zero
  refine ⟨L, hL, hN, i, fun v ratio_le_sum_cross => eigenvalue_implies_algebraic _ i fix v fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hσ)
  exact ratio_le_sum_cross τ hτ

theorem exists_trivial_action_subgroup (X : shimura_data_matrix_quadratic_forms g k Γ) (b : pair_of_rational_vectors (Fin g)) :
    ∃ S : Subgroup Γ, S.index ≠ 0 ∧ ∀ σ ∈ S, X.action σ (b : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = b := by
  obtain ⟨n, n₀, hn⟩ := X.bounded_element_in_closure b
  let : MulAction Γ (pair_of_rational_vectors (Fin g) ⧸ X.lattice) :=
    { smul σ y := X.action σ y
      one_smul y := congr($(map_one X.action) y)
      mul_smul σ τ y := congr($(map_mul X.action σ τ) y) }
  have fin : {y : pair_of_rational_vectors (Fin g) ⧸ X.lattice | n • y = 0}.Finite :=
    Set.finite_of_encard_le_coe (X.torsion_bound_abelian_variety n₀)
  have sub : MulAction.orbit Γ (b : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ⊆ {y | n • y = 0} := by
    rintro _ ⟨σ, rfl⟩
    change n • X.action σ (b : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = 0
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hn, map_zero]
  refine ⟨MulAction.stabilizer Γ (b : pair_of_rational_vectors (Fin g) ⧸ X.lattice), ?_, fun σ hσ => hσ⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos (fin.subset sub)).2 ⟨_, MulAction.mem_orbit_self _⟩).ne'

theorem descent_to_intermediate_field (X : shimura_data_matrix_quadratic_forms g k Γ) {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.form_even_nonvanishing_structure r F)
    (hG : X.form_even_nonvanishing_structure s G) (ne : ∀ a, ∃ l, F l a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (β : ℂ), (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ a, X.is_g_invariant_measurable a → (∃ x, residue_pair_def i x (F · a)) ∧ (∃ y, residue_pair_def i y (G · a)) ∧
        ∃ w, residue_pair_def i w (Sum.elim (fun l => F l a ^ s ^ 2) fun j => β * G j a ^ r ^ 2) := by
  obtain ⟨HF, bound_transfer, h_log_norm_identity⟩ := hF.lift_preserves
  obtain ⟨group_action_analytic_chart_data, h_step_bound_3, hHG⟩ := hG.lift_preserves
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have modular_form_cond (l : ι) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice ((r * s) ^ 2) (F l ^ s ^ 2) := by
    rw [show (r * s) ^ 2 = s ^ 2 * r ^ 2 by ring]
    exact power_preserves (hF.form l) _
  have weighted_monomial_sum_weighted_monomial_sum_bound (j : κ) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice ((r * s) ^ 2) (G j ^ r ^ 2) := by
    rw [show (r * s) ^ 2 = r ^ 2 * s ^ 2 by ring]
    exact power_preserves (hG.form j) _
  have smul_pow (d : ℂ) (n : ℕ) (H : V (Fin g) → ℂ) : (d • H) ^ n = d ^ n • H ^ n :=
    funext fun x => by simp [mul_pow]
  obtain ⟨β, K, hK, hβ, key⟩ : ∃ (β : ℂ) (K : Subgroup Γ), K.index ≠ 0 ∧ (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ σ ∈ K, ∃ d d' : ℂ, (∀ l, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (F l) (d • F l)) ∧
        (∀ j, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (G j) (d' • G j)) ∧ σ.1 β * d' ^ r ^ 2 = β * d ^ s ^ 2 := by
    by_cases hz : ∀ j a, G j a = 0
    · refine ⟨0, HF ⊓ group_action_analytic_chart_data, Subgroup.index_inf_ne_zero bound_transfer h_step_bound_3, Or.inr hz, fun σ hσ => ?_⟩
      obtain ⟨d, -, hd⟩ := h_log_norm_identity σ hσ.1
      obtain ⟨d', -, hd'⟩ := hHG σ hσ.2
      exact ⟨d, d', hd, hd', by simp⟩
    push Not at hz
    obtain ⟨j₀, a₀, h₀⟩ := hz
    obtain ⟨b, hb⟩ : ∃ b, G j₀ (replace_form b) ≠ 0 := by
      by_contra hb
      push Not at hb
      exact h₀ (congrFun (vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies (hG.form j₀).1 hb) a₀)
    obtain ⟨l₁, hl₁⟩ := ne (replace_form b)
    obtain ⟨S, S₀, hS⟩ := exists_trivial_action_subgroup X b
    refine ⟨F l₁ (replace_form b) ^ s ^ 2 / G j₀ (replace_form b) ^ r ^ 2, HF ⊓ group_action_analytic_chart_data ⊓ S,
      Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero bound_transfer h_step_bound_3) S₀,
      Or.inl (div_ne_zero (pow_ne_zero _ hl₁) (pow_ne_zero _ hb)), fun σ hσ => ?_⟩
    obtain ⟨d, d₀, hd⟩ := h_log_norm_identity σ hσ.1.1
    obtain ⟨d', h_finrank_pos_3, hd'⟩ := hHG σ hσ.1.2
    obtain ⟨c, c₀, hc⟩ := shimura_data_matrix_quadratic_forms.evaluation_of_sl2_at_point ((r * s) ^ 2) (hS σ hσ.2)
    have lift_upper_half_plane := hc _ _ ((eigenvalue_eigenspace_submodule _ _ _).smul_mem (d ^ s ^ 2) (modular_form_cond l₁))
      (smul_pow d _ (F l₁) ▸ ring_aut_power_relation (hd l₁) (s ^ 2))
    have gb_result := hc _ _ ((eigenvalue_eigenspace_submodule _ _ _).smul_mem (d' ^ r ^ 2) (weighted_monomial_sum_weighted_monomial_sum_bound j₀))
      (smul_pow d' _ (G j₀) ▸ ring_aut_power_relation (hd' j₀) (r ^ 2))
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, map_pow] at lift_upper_half_plane gb_result
    refine ⟨d, d', hd, hd', ?_⟩
    rw [map_div₀, map_pow, map_pow, lift_upper_half_plane, gb_result]
    field_simp
  obtain ⟨L, hL, hN, i, hi⟩ := subgroup_eigenvalue_algebraicity hΓ K hK
  refine ⟨L, hL, hN, i, β, hβ, fun a ha => ⟨hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_⟩⟩
  · obtain ⟨d, -, hd, -, -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ r hF.ne_zero hF.even
    refine ⟨κ * d, fun l => ?_⟩
    rw [hκ _ _ (hF.form l) ((eigenvalue_eigenspace_submodule _ _ _).smul_mem d (hF.form l)) (hd l)]
    simp [mul_assoc]
  · obtain ⟨-, d', -, hd', -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ s hG.ne_zero hG.even
    refine ⟨κ * d', fun j => ?_⟩
    rw [hκ _ _ (hG.form j) ((eigenvalue_eigenspace_submodule _ _ _).smul_mem d' (hG.form j)) (hd' j)]
    simp [mul_assoc]
  · obtain ⟨d, d', hd, hd', eβ⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ (r * s) rs₀ (hF.even.mul_right s)
    refine ⟨κ * d ^ s ^ 2, ?_⟩
    rintro (l | j)
    · have e := hκ _ _ (modular_form_cond l) ((eigenvalue_eigenspace_submodule _ _ _).smul_mem (d ^ s ^ 2) (modular_form_cond l))
        (smul_pow d _ (F l) ▸ ring_aut_power_relation (hd l) (s ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inl, e]
      ring
    · have e := hκ _ _ (weighted_monomial_sum_weighted_monomial_sum_bound j) ((eigenvalue_eigenspace_submodule _ _ _).smul_mem (d' ^ r ^ 2) (weighted_monomial_sum_weighted_monomial_sum_bound j))
        (smul_pow d' _ (G j) ▸ ring_aut_power_relation (hd' j) (r ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inr, map_mul, e]
      linear_combination (κ * G j a ^ r ^ 2) * eβ

end matrix_quadratic_forms_2.height_approximation_main.dual_height_comparison
