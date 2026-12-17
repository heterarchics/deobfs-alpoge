import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.submodule_valuation_rank

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem rank_nullity_submodule_submodule_valuation_rank (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem valuation_positive_on_submodule {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : has_orthogonal_basis b ν W) {v : V}
    (frame_derivative_formula : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span v (by rw [hs]; exact frame_derivative_formula)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem seminorm_map_le_original (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (frame_derivative_formula : v ∈ W) :
    derivation_quotient_rule_derivation_quotient_extension ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, frame_derivative_formula, rfl, rfl⟩

theorem valuation_invariant_on_submodule (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    derivation_quotient_rule_derivation_quotient_extension ν f W y = derivation_quotient_rule_derivation_quotient_extension ν f Y y := by
  unfold derivation_quotient_rule_derivation_quotient_extension
  congr 1
  ext s
  constructor
  · rintro ⟨v, frame_derivative_formula, hfv, rfl⟩
    exact ⟨v, hYX v frame_derivative_formula (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, frame_derivative_formula, hfv, rfl⟩
    exact ⟨v, hY frame_derivative_formula, hfv, rfl⟩

end Linear

theorem neg_mul_le_of_eps {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section uniform_derivation_witness

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem valuation_implies_finite_dimensional {V : Type} [AddCommGroup V] [Module Ω V] {ν : ring_hom_data L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : admissible_norm ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem norm_bot_eq_zero (hM : integral_valuation_structure_implication) (hb : transcendental_extension_setup L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : ring_hom_data L t → V → ℝ≥0) : volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : ring_hom_data L t => neg_log (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [neg_log]
  have h2 : (fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [atom_2, neg_log]
  unfold volume_of_submodule
  rw [h2]
  rw [h1] at h
  exact h

theorem valuation_quotient_decomposition (hQ : norm_under_linear_map) (hb : transcendental_extension_setup L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : ring_hom_data L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : admissible_norm ν U) (hS : S ≤ U) :
    admissible_norm (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) S.mkQ U) (U.map S.mkQ) ∧
      volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) S.mkQ U) (U.map S.mkQ) = volume_of_submodule ν U - volume_of_submodule ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := valuation_implies_finite_dimensional hU
  have hr := rank_nullity_submodule_submodule_valuation_rank S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem valuation_quotient_preserves_approximation (hQ : norm_under_linear_map) (hD : norm_downward_closed) (hb : transcendental_extension_setup L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : admissible_norm ν W)
    (hS : S ≤ W) (hn : lipschitz_volume_bound ν W a) : lipschitz_volume_bound (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold lipschitz_volume_bound
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have quadratic_form_decomp : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : admissible_norm ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := valuation_quotient_decomposition hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := valuation_quotient_decomposition hQ hb ν hY quadratic_form_decomp
  have hc : volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) S.mkQ W) X =
      volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    valuation_cong_on_submodule fun b y hy => valuation_invariant_on_submodule (ν b) S.mkQ hYW (fun v frame_derivative_formula hfv => ⟨frame_derivative_formula, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem bilinear_map_valuation_lower_bound (hN : valuation_lattice_structure_implication) (hM : integral_valuation_structure_implication) (hD : norm_downward_closed) (hL : norm_on_cyclic_submodule) (hQ : norm_under_linear_map)
    (h_covariance : subadditivity_under_linear_map) (hS : density_of_minimal_vectors) (hb : transcendental_extension_setup L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : ring_hom_data L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : admissible_norm ν' W') (hn' : lipschitz_volume_bound ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : ring_hom_data L t → V → ℝ≥0) (nu_prime : ring_hom_data L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → admissible_norm ν W → lipschitz_volume_bound ν W a →
      admissible_norm nu_prime (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', nu_prime b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ volume_of_submodule nu_prime (Submodule.map₂ g W W') := by
  have := valuation_implies_finite_dimensional hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν nu_prime g W hr hW hn hU hg
    have := valuation_implies_finite_dimensional hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, norm_bot_eq_zero hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν nu_prime g W hr hW hn hU hg
    have := valuation_implies_finite_dimensional hW
    have h_w_nonneg : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, h_t_sub, cons_le_sum_pairs, h_val_lt_one_12⟩ := hS L Ω t hb V V V ν W ε hW h_w_nonneg hε
    have eventually_near_zero_3 : -a ≤ volume_of_submodule ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [norm_bot_eq_zero hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have h_norm_lower : -a - ε ≤ norm_of_vector ν v := by linarith
    have h_map_le_map2 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g h_t_sub hx
    have hA₁ : admissible_norm nu_prime (W'.map (g v)) := hD L Ω t hb V'' V'' V'' nu_prime _ _ hU h_map_le_map2
    have has_deriv_at_smul_single := hL L Ω t hb V V V ν W v hW h_t_sub cons_le_sum_pairs
    have is_unit_preserved_under_ring_map := h_covariance L Ω t hb V' V'' V' ν' nu_prime (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => valuation_positive_on_submodule (hW.1 b) h_t_sub cons_le_sum_pairs) has_deriv_at_smul_single.1 (fun b v' hv' => hg b v h_t_sub v' hv')
    have hr₁ := rank_nullity_submodule_submodule_valuation_rank (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have q1_nat_degree : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ volume_of_submodule nu_prime (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have h_mul_self_sqrt : norm_of_vector ν v = step_mean fun b => neg_log (ν b v) := rfl
      rw [← h_mul_self_sqrt] at is_unit_preserved_under_ring_map
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have h_meromorphic_entries : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have w_map_commute : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', h_meromorphic_entries v' hv']
    have h_submodule_map_eq : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [w_map_commute w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← w_map_commute w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have h_s_le_bound : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr h_t_sub
    obtain ⟨h_quotient, -, complex_holomorphic_derivative⟩ := valuation_quotient_decomposition hQ hb ν hW h_s_le_bound
    obtain ⟨hAU, h_valuation_decomp, entrywise_differentiability_quadratic_form_factorization⟩ := valuation_quotient_decomposition hQ hb nu_prime hU h_map_le_map2
    have h_finrank_eq_4 : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [complex_holomorphic_derivative, hr, finrank_span_singleton cons_le_sum_pairs]
        push_cast
        ring
      exact_mod_cast h1
    have h_approximation := valuation_quotient_preserves_approximation hQ hD hb ν hW h_s_le_bound hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        derivation_quotient_rule_derivation_quotient_extension (nu_prime b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          derivation_quotient_rule_derivation_quotient_extension (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, remaining_component⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).valuation_preserved_2 (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← remaining_component, ← hfw, w_map_commute w v' hv']
      exact (seminorm_map_le_original _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← h_submodule_map_eq] at hAU h_valuation_decomp entrywise_differentiability_quadratic_form_factorization
    have ih_result_5 := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) (Ω ∙ v).mkQ W)
      (fun b => derivation_quotient_rule_derivation_quotient_extension (nu_prime b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) h_finrank_eq_4 h_quotient h_approximation hAU hbound
    rw [h_valuation_decomp, entrywise_differentiability_quadratic_form_factorization] at ih_result_5
    linarith

end uniform_derivation_witness

end bounded_height_framework.reduced_basis_valuation.submodule_valuation_rank

namespace bounded_height_framework.reduced_basis_valuation

open Module submodule_valuation_rank

theorem eleven_hypothesis_implication_chain : eleven_hypotheses_imply_subadditivity := by
  intro hN hM hD _ hL hQ h_covariance _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' nu_prime f W W' a a' hW hW'
    hU hf hn hn'
  unfold lipschitz_volume_bound
  intro U' hU'
  obtain ⟨h_a_le_bound, h_q_in_omega_set, hrq⟩ := valuation_quotient_decomposition hQ hb nu_prime hU hU'
  rw [Submodule.map_map₂] at h_a_le_bound h_q_in_omega_set hrq
  rw [← hrq, ← h_q_in_omega_set]
  refine neg_mul_le_of_eps (Nat.cast_nonneg _) fun ε hε => ?_
  refine bilinear_map_valuation_lower_bound hN hM hD hL hQ h_covariance hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn h_a_le_bound fun b v frame_derivative_formula v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (seminorm_map_le_original _ _ _ (Submodule.apply_mem_map₂ f frame_derivative_formula hv')).trans (hf b v frame_derivative_formula v' hv')

end bounded_height_framework.reduced_basis_valuation
