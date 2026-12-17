import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.cone_type

open Module reduced_basis_valuation
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem up_add_graded_family_basis_construction (e e' : Fin ρ → Ω) : up F (e + e') = up F e + up F e' := by
  ext <;> simp [up]

theorem up_commutes_with_smul (c : Ω) (e : Fin ρ → Ω) : up F (c • e) = algebraMap Ω F c • up F e := by
  ext <;> simp [up, Algebra.smul_def]

theorem scale_zero_id : up F (0 : Fin ρ → Ω) = 0 := by
  ext <;> simp [up]

def cross_product_finset (d : Finset (ExtData Ω F ρ)) : Finset F := (d ×ˢ d).image fun p => p.1.g.2 * p.2.s

def pairwise_smul_image (E : Ext Ω F ρ r) (d : Finset (ExtData Ω F ρ)) : Finset (F × F) :=
  (d ×ˢ d).image fun p => p.1.s • ratio_pair E.a E.X.D p.2.φ

theorem pairwise_smul_image_set_eq (E : Ext Ω F ρ r) (d : Finset (ExtData Ω F ρ)) :
    (pairwise_smul_image E d : Set (F × F)) = {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • ratio_pair E.a E.X.D i''.φ} := by
  ext ω
  simp only [pairwise_smul_image, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [Field Ω] [Algebra Ω F] in
theorem sup_valuation_cross_product (V : ValuationSubring F) {d : Finset (ExtData Ω F ρ)} (hd : d.Nonempty) :
    (cross_product_finset d).sup V.valuation = sign_of_bool d V * value_group_s d V := by
  obtain ⟨i, hi, hi'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  obtain ⟨j, hj, hj'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  have e1 : sign_of_bool d V = V.valuation i.g.2 := hi'
  have e2 : value_group_s d V = V.valuation j.s := hj'
  rw [cross_product_finset, Finset.sup_image, e1, e2]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · rw [Finset.mem_product] at hp
    simp only [Function.comp_apply, map_mul]
    exact mul_le_mul' (hi' ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hp.1)
      (hj' ▸ Finset.le_sup (f := fun i => V.valuation i.s) hp.2)
  · rw [← map_mul]
    exact Finset.le_sup (f := V.valuation ∘ fun p : ExtData Ω F ρ × ExtData Ω F ρ => p.1.g.2 * p.2.s) (b := (i, j))
      (Finset.mem_product.2 ⟨hi, hj⟩)

theorem valuation_log_pair_in_set {V : ValuationSubring F} {U : Submodule V (multiplicative_submultiplicative F ρ)} {u : F} (hu : u ≠ 0)
    (hU : ∀ j, u • up F (Pi.single j (1 : Ω)) ∈ U) (v : Fin ρ → F) (frame_derivative_formula : ∀ j, v j / u ∈ V) :
    ((v, 0) : multiplicative_submultiplicative F ρ) ∈ U := by
  have e : ((v, 0) : multiplicative_submultiplicative F ρ) = ∑ j, (v j / u) • (u • up F (Pi.single j (1 : Ω))) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp [up, Pi.single_apply]
      field_simp
    · rw [Prod.snd_sum]
      simp [up]
  rw [e]
  exact U.sum_mem fun j _ => valuation_ring_smul_mem (frame_derivative_formula j) (hU j)

theorem up_span_mem_submodule {b₀ : Valuation Ω ℝ≥0} {d : Finset (ExtData Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) = ⊤)
    {U : Submodule V (multiplicative_submultiplicative F ρ)} (u : F) (hU : ∀ e ∈ bounded_degree_set b₀ d, u • up F e ∈ U) (e : Fin ρ → Ω) :
    u • up F e ∈ U := by
  obtain ⟨⟨i₀, hi₀, hc₀⟩, homogeneous_submodule_as_span⟩ := hadm
  obtain ⟨m, hm, hmax⟩ :=
    (d.filter fun i => i.c ≠ 0).exists_max_image (fun i => b₀ i.c) ⟨i₀, by simp [hi₀, hc₀]⟩
  rw [Finset.mem_filter] at hm
  have hm0 : b₀ m.c ≠ 0 := (Valuation.ne_zero_iff b₀).2 hm.2
  have hb : ∀ v ∈ e_image_finset d, m.c⁻¹ • v ∈ bounded_degree_set b₀ d := by
    intro v frame_derivative_formula i hi
    by_cases hci : i.c = 0
    · simp [hci]
    · have hle : b₀ (i.c * m.c⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hm0)]
        exact hmax i (by simp [hi, hci])
      rw [smul_smul]
      exact Submodule.smul_mem _ (⟨_, hle⟩ : b₀.integer) (Submodule.subset_span frame_derivative_formula)
  have he : e ∈ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) := homogeneous_submodule_as_span ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem v frame_derivative_formula =>
    have e1 : u • up F v = algebraMap Ω F m.c • (u • up F (m.c⁻¹ • v)) := by
      rw [up_commutes_with_smul, smul_comm u, smul_smul, ← map_mul, mul_inv_cancel₀ hm.2, map_one, one_smul]
    rw [e1]
    exact valuation_ring_smul_mem (hV _) (hU _ (hb v frame_derivative_formula))
  | zero => rw [scale_zero_id, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [up_add_graded_family_basis_construction, smul_add]; exact U.add_mem hx hy
  | smul c x _ hx => rw [up_commutes_with_smul, smul_comm]; exact valuation_ring_smul_mem (hV c) hx


theorem forall_valuation_subring_membership (extended_model : integral_valuation_structure L t) (hs : main_theorems_and_valuation_conditions.ultraproduct_transfer_framework) {W : Type} [AddCommGroup W] [Module F W]
    (G : Finset W) (w : W) (h : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w ∈ energy_vector G V) :
    generic_valuation_property fun b : ring_hom_data L t => ∀ V : ValuationSubring F, adjoin_simple_condition b.1 V → w ∈ energy_vector G V := by
  obtain ⟨A, hA⟩ := hs Ω F W G w h
  refine nonempty_prop_monotone (valuation_bound_on_transcendental extended_model A) fun b hb V hV => ?_
  simpa using hA V 1 V.one_mem fun a ha => by simpa using hV a (hb a ha).1

theorem single_smul_mem {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ExtData Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) = ⊤) (hf : approximation_conditions_one_point_action_gl_transform t E b₀ d V)
    {i : ExtData Ω F ρ} (hi : i ∈ d) (j : Fin ρ) : i.s • up F (Pi.single j (1 : Ω)) ∈ energy_vector (g_image_finset d) V := by
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, h_deformation⟩, -⟩ := hf
  have hmem : u • up F (Pi.single j (1 : Ω)) ∈ Submodule.span V (g_image_finset d : Set (multiplicative_submultiplicative F ρ)) := by
    rw [h_deformation]
    exact up_span_mem_submodule hV hadm u (fun e he => Submodule.subset_span (.inl ⟨e, he, rfl⟩)) _
  have hc : i.s / u ∈ V := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi)
  have e : i.s • up F (Pi.single j (1 : Ω)) = (i.s / u) • (u • up F (Pi.single j (1 : Ω))) := by
    rw [smul_smul, div_mul_cancel₀ _ hu]
  rw [e]
  exact valuation_ring_smul_mem hc hmem

theorem cross_term_mem {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ExtData Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) (hd : d.Nonempty) (hf : approximation_conditions_one_point_action_gl_transform t E b₀ d V)
    (hc : sign_of_bool d V ^ 3 * level_weight t E V = value_group_s d V ^ 3 * E.l.sup V.valuation) {k k' : ExtData Ω F ρ} (hk : k ∈ d)
    (hk' : k' ∈ d) (j : Fin ρ) : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ energy_vector (cross_product_finset d) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, ⟨p, -, -, w, h_deformation⟩, h_poly_ineq⟩ := hf
  have h_const_apply : level_weight t E V ≠ 0 := by
    simp only [level_weight]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have zv_pow_eq_one : V.valuation σ = V.valuation x * sign_of_bool d V := by
    refine integral_element_structure.value_group_pow_injective (n := 3) (by norm_num) (mul_right_cancel₀ h_const_apply ?_)
    rw [h_poly_ineq, mul_pow, mul_assoc, hc, map_mul, mul_pow, hvu, mul_assoc]
  have key : ∀ h ∈ Submodule.span V ((fun e => u • up F e) '' bounded_degree_set b₀ d ∪ {(u / x) • up F p, (w, σ)}),
      V.valuation h.2 ≤ V.valuation σ ∧ ∀ j, V.valuation (h.1 j - h.2 / σ * w j) ≤ V.valuation (u / x) := by
    have h_tendsto_sum : u / x ≠ 0 := div_ne_zero hu hx
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      rcases hh with ⟨e, -, rfl⟩ | hh
      · refine ⟨by simp [up], fun j => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h_tendsto_sum).2 ?_⟩
        have : ((u • up F e).1 j - (u • up F e).2 / σ * w j) / (u / x) = x * algebraMap Ω F (e j) := by
          simp [up]
          field_simp
        rw [this]
        exact V.mul_mem _ _ hxV (hV _)
      · rcases hh with rfl | rfl
        · refine ⟨by simp [up], fun j => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h_tendsto_sum).2 ?_⟩
          have : (((u / x) • up F p).1 j - ((u / x) • up F p).2 / σ * w j) / (u / x) = algebraMap Ω F (p j) := by
            simp [up]
            field_simp
          rw [this]
          exact hV _
        · exact ⟨le_rfl, fun j => by simp [div_self hσ]⟩
    | zero => simp
    | add h h' _ _ ih ih' =>
      refine ⟨(V.valuation.map_add _ _).trans (max_le ih.1 ih'.1), fun j => ?_⟩
      have e : (h + h').1 j - (h + h').2 / σ * w j = (h.1 j - h.2 / σ * w j) + (h'.1 j - h'.2 / σ * w j) := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      rw [e]
      exact (V.valuation.map_add _ _).trans (max_le (ih.2 j) (ih'.2 j))
    | smul c h _ ih =>
      have hc1 : V.valuation (c : F) ≤ 1 := V.valuation_le_one c
      refine ⟨?_, fun j => ?_⟩
      · change V.valuation ((c : F) * h.2) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_of_le hc1 ih.1
      · have e : (c • h).1 j - (c • h).2 / σ * w j = (c : F) * (h.1 j - h.2 / σ * w j) := by
          change (c : F) * h.1 j - (c : F) * h.2 / σ * w j = _
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_of_le hc1 (ih.2 j)
  have final_assembly_result : ∀ k ∈ d, k.g ∈ Submodule.span V ((fun e => u • up F e) '' bounded_degree_set b₀ d ∪ {(u / x) • up F p, (w, σ)}) :=
    fun k hk => h_deformation ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))
  obtain ⟨h1, h2⟩ := key _ (final_assembly_result k hk)
  obtain ⟨h_coeff_eq_15, h2'⟩ := key _ (final_assembly_result k' hk')
  refine (mem_valuation_ideal_iff V (cross_product_finset d) _).2 ?_
  have e : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j =
      k'.g.2 * (k.g.1 j - k.g.2 / σ * w j) - k.g.2 * (k'.g.1 j - k'.g.2 / σ * w j) := by
    ring
  have hb : V.valuation σ * V.valuation (u / x) = sign_of_bool d V * value_group_s d V := by
    rw [zv_pow_eq_one, map_div₀, hvu, mul_assoc, mul_comm (V.valuation x), mul_assoc, div_mul_cancel₀ _ hx0]
  rw [sup_valuation_cross_product V hd, e, ← hb]
  refine (V.valuation.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_mul' h_coeff_eq_15 (h2 j)
  · exact mul_le_mul' h1 (h2' j)

theorem sufficient_condition_up_map_and_cross_product_valuation {b : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ExtData Ω F ρ)} {V : ValuationSubring F}
    (hV : adjoin_simple_condition b V) (hd : d.Nonempty) (hball : bounded_degree_set b d = {v | ∀ j, b (v j) ≤ 1}) (transcendence_basis_implies_intermediate_field_generation : value_group_s d V ≠ 0)
    (hsg : sign_of_bool d V ≠ 0) (hc : sign_of_bool d V ^ 3 * level_weight t E V = value_group_s d V ^ 3 * E.l.sup V.valuation)
    (ha : ∀ i ∈ d, ∀ j, i.s • up F (Pi.single j (1 : Ω)) ∈ energy_vector (g_image_finset d) V)
    (hm : ∀ k ∈ d, ∀ k' ∈ d, ∀ j, k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ energy_vector (cross_product_finset d) V) : approximation_conditions_one_point_action_gl_transform t E b d V := by
  obtain ⟨m, h_half_dim, h_mu_bound_2⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  obtain ⟨m', h_tau_last, filter_eval_clear_denominator⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  have hvu : value_group_s d V = V.valuation m.s := h_mu_bound_2
  have injective_power_product : sign_of_bool d V = V.valuation m'.g.2 := filter_eval_clear_denominator
  have hu : m.s ≠ 0 := fun h => transcendence_basis_implies_intermediate_field_generation (by rw [hvu, h, map_zero])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by rw [injective_power_product, h, map_zero])
  obtain ⟨i₀, hi₀⟩ := hd
  have sieve_exists : ∀ j, Pi.single j (1 : Ω) ∈ bounded_degree_set b d := by
    intro j
    rw [hball]
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨m.s, 1, m'.g.2, hu, one_ne_zero, hσ, hvu.symm, V.one_mem,
    ⟨(0 : Fin ρ → Ω), by rw [hball]; simp,
      ⟨(0 : Ω), i₀.e, Finset.mem_image_of_mem _ hi₀, (zero_smul Ω i₀.e).symm⟩, m'.g.1, ?_⟩, ?_⟩
  · set R := Submodule.span V
      ((fun e => m.s • up F e) '' bounded_degree_set b d ∪ {(m.s / 1) • up F (0 : Fin ρ → Ω), (m'.g.1, m'.g.2)})
    have hU : Submodule.span V (g_image_finset d : Set (multiplicative_submultiplicative F ρ)) = energy_vector (g_image_finset d) V := rfl
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_le.2 fun g hg => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      have hR1 : ∀ j, m.s • up F (Pi.single j (1 : Ω)) ∈ R :=
        fun j => Submodule.subset_span (.inl ⟨_, sieve_exists j, rfl⟩)
      have valuation_compat : ((m'.g.1, m'.g.2) : multiplicative_submultiplicative F ρ) ∈ R := Submodule.subset_span (.inr (by simp))
      have transfer_prop_a : k.g.2 / m'.g.2 ∈ V := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hσ).1 (injective_power_product ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hk)
      have e : k.g = (k.g.2 / m'.g.2) • ((m'.g.1, m'.g.2) : multiplicative_submultiplicative F ρ) +
          ((fun j => k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j, 0) : multiplicative_submultiplicative F ρ) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp
        · simp [div_mul_cancel₀ _ hσ]
      rw [e]
      refine R.add_mem (valuation_ring_smul_mem transfer_prop_a valuation_compat) (valuation_log_pair_in_set hu hR1 _ fun j => ?_)
      have exists_orthogonal_nilpotent_element := (mem_valuation_ideal_iff V (cross_product_finset d) _).1 (hm k hk m' h_tau_last j)
      rw [sup_valuation_cross_product V ⟨i₀, hi₀⟩, hvu, injective_power_product, ← map_mul] at exists_orthogonal_nilpotent_element
      have e2 : (k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j) / m.s =
          (m'.g.2 * k.g.1 j - k.g.2 * m'.g.1 j) / (m'.g.2 * m.s) := by
        field_simp
      rw [e2]
      exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (mul_ne_zero hσ hu)).1 exists_orthogonal_nilpotent_element
    · rw [hU]
      rcases hg with ⟨e, he, rfl⟩ | hg
      · have e1 : m.s • up F e = ((fun j => m.s * algebraMap Ω F (e j), 0) : multiplicative_submultiplicative F ρ) := by
          ext <;> simp [up]
        show m.s • up F e ∈ energy_vector (g_image_finset d) V
        rw [e1]
        refine valuation_log_pair_in_set hu (ha m h_half_dim) _ fun j => ?_
        rw [mul_div_cancel_left₀ _ hu]
        rw [hball] at he
        exact hV _ (he j)
      · rcases hg with rfl | rfl
        · rw [scale_zero_id, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h_tau_last))
  · rw [one_mul, ← hvu, ← injective_power_product]
    exact hc

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.cone_type

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation cone_type
open scoped NNReal Classical Matrix

theorem extended_scheme_valuation_compatibility : extended_scheme_hyperelliptic_implication_prop := by
  intro k valuation_extension_property_via_adjoin _ theta_in_nonunits L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n d hF
  have extended_model : integral_valuation_structure L t := k.local_existence_main hB
  have hd : d.Nonempty := let ⟨i, hi, _⟩ := hF.adm.base.1; ⟨i, hi⟩
  have h_not_in_b := theta_in_nonunits L Ω F t hB hg ρ r E η ξ hE n d hF.adm
  obtain ⟨b₁, hb₁⟩ := nonempty_measurable_set k hB h_not_in_b
  have full : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ b : Valuation Ω ℝ≥0, adjoin_simple_condition b V :=
    fun V hV _ a _ => hV a
  have hA : ∀ p ∈ d ×ˢ (Finset.univ : Finset (Fin ρ)), generic_valuation_property fun b : ring_hom_data L t => ∀ V : ValuationSubring F,
      adjoin_simple_condition b.1 V → p.1.s • up F (Pi.single p.2 (1 : Ω)) ∈ energy_vector (g_image_finset d) V := fun p hp =>
    forall_valuation_subring_membership extended_model valuation_extension_property_via_adjoin.lift_to_QD _ _ fun V hV =>
      single_smul_mem hV hF.adm.base (hF.submodule_family_from_aux V (full V hV _)) (Finset.mem_product.1 hp).1 p.2
  have hM : ∀ p ∈ d ×ˢ d ×ˢ (Finset.univ : Finset (Fin ρ)), generic_valuation_property fun b : ring_hom_data L t =>
      ∀ V : ValuationSubring F, adjoin_simple_condition b.1 V → p.2.1.g.2 * p.1.g.1 p.2.2 - p.1.g.2 * p.2.1.g.1 p.2.2 ∈
        energy_vector (cross_product_finset d) V := fun p hp =>
    forall_valuation_subring_membership extended_model valuation_extension_property_via_adjoin.lift_to_QD _ _ fun V hV => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h2, -⟩ := Finset.mem_product.1 h2
      exact cross_term_mem hV hd (hF.submodule_family_from_aux V (full V hV _)) (hb₁.2.2.2.2 V (full V hV _)).2.2 h1 h2 p.2.2
  have hL : ∀ i ∈ d, generic_valuation_property fun b : ring_hom_data L t => ∀ V : ValuationSubring F, adjoin_simple_condition b.1 V →
      valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ i.g ∈ energy_vector (pairwise_smul_image E d) V := fun i hi =>
    forall_valuation_subring_membership extended_model valuation_extension_property_via_adjoin.lift_to_QD _ _ fun V hV => by
      change _ ∈ Submodule.span V _
      rw [pairwise_smul_image_set_eq]
      exact hF.log V (full V hV _) i hi
  refine nonempty_prop_monotone (extended_model.both _ _ h_not_in_b (extended_model.both _ _ (generic_filter_finite_conj extended_model _ hA)
    (extended_model.both _ _ (generic_filter_finite_conj extended_model _ hM) (generic_filter_finite_conj extended_model _ hL)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl⟩
  refine ⟨hF.adm, fun V hV => ?_, fun V hV i hi => ?_, ⟨0, fun v frame_derivative_formula => by simpa using hκ v frame_derivative_formula⟩⟩
  · obtain ⟨transcendence_basis_implies_intermediate_field_generation, hsg, hc⟩ := hs V hV
    exact sufficient_condition_up_map_and_cross_product_valuation hV hd hball transcendence_basis_implies_intermediate_field_generation hsg hc
      (fun i hi j => ha (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩) V hV)
      (fun k hk k' hk' j =>
        hm (k, k', j) (Finset.mem_product.2 ⟨hk, Finset.mem_product.2 ⟨hk', Finset.mem_univ _⟩⟩) V hV)
  · have := hl i hi V hV
    change _ ∈ Submodule.span V _ at this
    rwa [pairwise_smul_image_set_eq] at this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

