import Proofs.adjoin_height_transfer
import Proofs.cone_lift_house_bound

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height
open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

namespace bounded_height_framework.height_valuation_transfer

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : auxiliary_polynomial_system_height_bound_transcendence L K}

theorem specialization_compatibility_height_valuation_transfer.element_in_composed_place_or_inverse {s : pointed_stalk_hom K F} {y : Fin (X.M + 1) → F} (hc : specialization_compatibility_height_valuation_transfer X s.A s.φ y) {π : pointed_stalk_hom F N}
    (hπ : schneider_transcendence_height.dominates_or_invertible π) {a : K} (ha : a ∈ galois_descent_specialization_result X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have frame_derivative_formula : s.val c = 0 := (val_agrees_with_phi_height_bound_roth_theorem_2 s h).trans h0
    exact ⟨comp_domain_mem_iff.2 ⟨h, frame_derivative_formula ▸ zero_mem _⟩, by rw [comp_val_apply, frame_derivative_formula, val_at_zero_is_zero]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact comp_valuation_unit_or_zero hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem valuation_ring_solution_bound.map [DecidableEq F'] {Δ : delta_structure X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : valuation_ring_solution_bound Δ T y) :
    valuation_ring_solution_bound Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have frame_derivative_formula : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [frame_derivative_formula]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((comap_valuation_lt_one_iff_height_valuation_transfer ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (comap_valuation_lt_one_iff_height_valuation_transfer ψ O x).1 hx, fun l => ?_⟩
    have := (comap_valuation_order_comparison_height_valuation_transfer ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem number_field_finite_subset_range [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
    ∃ (F' : IntermediateField ℚ L) (ψ : F →+* F'), (⊤ : IntermediateField ℚ F').FG ∧
      (∀ a, algebraMap F' L (ψ a) = algebraMap F L a) ∧ ∀ a ∈ A, a ∈ Set.range (algebraMap F' L) := by
  classical
  obtain ⟨s, hs⟩ := hF
  let F' := IntermediateField.adjoin ℚ ((A ∪ s.image (algebraMap F L) : Finset L) : Set L)
  have hmem : ∀ a, algebraMap F L a ∈ F' := fun a => by
    have hle : IntermediateField.adjoin ℚ (s : Set F) ≤ F'.comap (algebraMap F L).toRatAlgHom :=
      IntermediateField.adjoin_le_iff.2 fun c hc => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    exact hle (hs ▸ trivial)
  exact ⟨F', (algebraMap F L).codRestrict F' hmem,
    (IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 ⟨_, rfl⟩), fun _ => rfl, fun a ha =>
      ⟨⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_union_left _ ha))⟩, rfl⟩⟩

theorem main_result_transfer_constants_condition : transfer_constants_condition := by
  classical
  intro smooth h_range_membership invertible_matrix_opens L K _ _ _ _ X Δ p m E Y τ f pred_trace_hyp h_trunc_error_bound last_component_3
  obtain ⟨r, t, nonvanishing_quotient_injectivity, G₀, -, hT₀, hrel⟩ := adjoin_transfer_implies_height_bound h_range_membership L K X Δ p m E τ f (Finset.univ.image Y.x) h_trunc_error_bound last_component_3
  obtain ⟨G, g, hG, gz_nonzero, hbo⟩ := invertible_matrix_opens L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X pred_trace_hyp
  let carlson_prop : Finset K := nonvanishing_quotient_injectivity ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun j_invariant_like : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn j_invariant_like.1 j_invariant_like.2))
  obtain ⟨A₁, hA₁⟩ := h_range_membership L K (Set.range X.x) carlson_prop
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        finite_nonvanishing_specializations X Y G {y | valuation_ring_solution_bound Δ T y} by
    refine ⟨G, g, hG, gz_nonzero, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := number_field_finite_subset_range hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, valuation_ring_solution_bound.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T affine_theta_formula hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_ih_result_5 : ∀ a ∈ carlson_prop, a ∈ galois_descent_specialization_result X F := fun a ha => adjoin_subset_valuation_ring_height_valuation_transfer
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.adjoin_eq_top_4]; trivial))
  choose q_parameter htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := exists_transcendence_basis_of_fg affine_theta_formula
  obtain ⟨h, kernel_zero_submodule, height_bound_with_discriminant_height_and_lattice_definitions, hA⟩ := schneider_transcendence_height.algebraic_height_bound_instance F (Fin r') t' (T ∪ Finset.univ.image q_parameter)
    (fun a _ => coord_ratios_algebraic ht' a)
  choose analytic_stratification_jets cramer_rule_det using hrel
  let B : ℕ → ℝ := fun d => max kernel_zero_submodule 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (analytic_stratification_jets d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := schneider_transcendence_height.implication_chain_four_holds_schneider_transcendence_height schneider_transcendence_height.valuation_extension_from_minimal_polynomial schneider_transcendence_height.finite_solution_set_schneider_transcendence_height_3
    F ι r' t' C affine_theta_formula ht'
  have aeval_y_g_zero : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, aeval_y_g_zero i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨term_gekrqf, y, hy, hmaps⟩
  obtain ⟨R, φ, center_eq_comap_3⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : pointed_stalk_hom K F := ⟨R, φ⟩
  have forall_lt_length_2 : specialization_compatibility_height_valuation_transfer X s.A s.φ y := center_eq_comap_3
  obtain ⟨h_log_height_nonneg_2, h_mid_4, h_cone_fibration⟩ := hbo F R φ y Q.rep hy.1 center_eq_comap_3 hmaps term_gekrqf
  have h_galois_descent : ∀ a ∈ G₀, (a : K) ∈ galois_descent_specialization_result X F := fun a ha => h_ih_result_5 _ (by simp [carlson_prop, ha])
  have h_applied_result_3 : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => h_mid_4 a ha (h_galois_descent a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = q_parameter i := fun i => htF i ▸ (forall_lt_length_2.val_algebraMap_eq_id (q_parameter i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => q_parameter i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ hypothesis_pi h_idx i
    have hL := nonneg_log_discriminant N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_idx (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ kernel_zero_submodule * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : kernel_zero_submodule * (d + H) ≤ max kernel_zero_submodule 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right kernel_zero_submodule 0)
      calc X ≤ max kernel_zero_submodule 0 * (d + H) := hX.trans h1
        _ ≤ max kernel_zero_submodule 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image q_parameter, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha h_log_height_bound =>
      hB _ (hA N π hypothesis_pi hinv a (Set.mem_insert_of_mem _ ha) h_log_height_bound)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_c_in_pi_a : ∀ c ∈ T, c ∈ π.A := fun c hc => h_idx (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := cramer_rule_det d N (comp π s) (T.image π.val) rfl
        (fun a ha => forall_lt_length_2.element_in_composed_place_or_inverse hπ (h_ih_result_5 a (by simp [carlson_prop, ha])))
        (fun a ha => comp_domain_mem_iff.2 ⟨h_applied_result_3 a ha, h_idx (Sum.inl ⟨a, ha⟩)⟩)
        (comp_valuation_rational_mem (k := F) hπ fun c => (forall_lt_length_2.val_algebraMap_eq_id c).2)
        (fun w hw => cone_lift_house_bound_main L K X Δ F N s π y T w forall_lt_length_2 hy hπ
          (fun j l => h_ih_result_5 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨h_c_in_pi_a c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [comp_val_apply, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (q_parameter i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (q_parameter i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (h_idx (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_c_in_pi_a c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (q_parameter i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (q_parameter i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ analytic_stratification_jets d * (1 + ℓ + ∑ i, logHeight₁ (π.val (q_parameter i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (analytic_stratification_jets d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (q_parameter i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (analytic_stratification_jets d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (analytic_stratification_jets d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_idx (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (h_idx (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π hypothesis_pi hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := h_cone_fibration i (h_galois_descent _ (aeval_y_g_zero i))
      rw [Pi.smul_apply, smul_eq_mul, val_agrees_with_phi_height_bound_roth_theorem_2 s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq h_log_height_nonneg_2.isUnit]

end bounded_height_framework.height_valuation_transfer
