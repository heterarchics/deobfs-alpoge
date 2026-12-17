import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem mem_height_module_iff (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (E : divisor_data k F)
    (α : valuation_subring_data_reduced_basis_valuation k F → F) : α ∈ bounded_by_divisor_span E ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.zero_base_valuation_arithmetic_laurent_series _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.field_valuation_mul hM (P.zero_algebraMap hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem height_module_monotone {E E' : divisor_data k F} (h : E ≤ E') : bounded_by_divisor_span E ≤ bounded_by_divisor_span E' :=
  Submodule.span_mono fun _ hα P => P.val_mono_valuation_algebraic_properties_3 (by have := h P; omega) (hα P)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem derivation_nonneg {D : divisor_data k F} (h : 0 ≤ D) : 0 ≤ D.degree_2 := by
  unfold divisor_data.degree_2 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) : divisor_data.degree_2 (Finsupp.single P 1 : divisor_data k F) = 1 := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

private theorem height_module_add_single_bound (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (hP : valuation_surjective_reduced_basis_valuation) (E : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ e : valuation_subring_data_reduced_basis_valuation k F → F,
      bounded_by_divisor_span (E + Finsupp.single P 1) ≤ bounded_by_divisor_span E ⊔ Submodule.span k {e} := by
  have hz : P.to_fin_conversion P.frame_K_of_other_place = 1 := P.valuation_uniformizer_val hP
  have norm_nonneg_z : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hP
  set e : valuation_subring_data_reduced_basis_valuation k F → F := Pi.single P (P.frame_K_of_other_place ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [bounded_by_divisor_span, Submodule.span_le]
  intro α hα
  have alpha_not_mem : P.upper_tail_sup (-(E P + 1)) (α P) := by simpa using hα P
  have obtain_decomp : P.upper_tail_sup (E P + 1) (P.frame_K_of_other_place ^ (E P + 1)) :=
    Or.inr (by rw [P.valuation_int_pow_scales hM norm_nonneg_z, hz, mul_one])
  have h_z_eq_neg_sum : P.upper_tail_sup (-(E P + 1)) (P.frame_K_of_other_place ^ (-(E P + 1))) :=
    Or.inr (by rw [P.valuation_int_pow_scales hM norm_nonneg_z, hz, mul_one])
  have h0 : P.upper_tail_sup 0 (α P * P.frame_K_of_other_place ^ (E P + 1)) := by simpa using P.field_valuation_mul hM alpha_not_mem obtain_decomp
  have h1 := P.val_residue_exists hV h0
  set c := P.val (α P * P.frame_K_of_other_place ^ (E P + 1))
  have hmem : α - c • e ∈ bounded_by_divisor_span E := by
    rw [mem_height_module_iff hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.frame_K_of_other_place ^ (E P + 1) - algebraMap k F c) * P.frame_K_of_other_place ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ norm_nonneg_z, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.field_valuation_mul hM h1 h_z_eq_neg_sum
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have h_upper_tail_bound_2 : Q.upper_tail_sup (-((E + Finsupp.single P 1 : divisor_data k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at h_upper_tail_bound_2
      simpa [he, Pi.single_eq_of_ne hQ] using h_upper_tail_bound_2
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem height_module_difference_finite_rank (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (hP : valuation_surjective_reduced_basis_valuation) (n : ℕ) : ∀ E B : divisor_data k F, E ≤ B → (B - E).degree_2 = n →
      ∃ s : Finset (valuation_subring_data_reduced_basis_valuation k F → F), (s.card : ℤ) ≤ (B - E).degree_2 ∧
        bounded_by_divisor_span B ≤ bounded_by_divisor_span E ⊔ Submodule.span k (s : Set (valuation_subring_data_reduced_basis_valuation k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B hb_applied total_coeff_degree
  by_cases h_sup_le_sup : B = E
  · subst h_sup_le_sup
    exact ⟨∅, by simp [divisor_data.degree_2], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact h_sup_le_sup (Finsupp.ext fun Q => le_antisymm (hno Q) (hb_applied Q))
  have h_single_le_bound : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using hb_applied Q
  have h_deriv_degree_le : (B - (E + Finsupp.single P 1)).degree_2 = (B - E).degree_2 - 1 := by
    rw [divisor_data.degree_sub, divisor_data.add_is_additive, witt_vector_single_valuation, divisor_data.degree_sub]; ring
  have hnn := derivation_nonneg (sub_nonneg.mpr h_single_le_bound)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).degree_2.toNat (by omega) _ B h_single_le_bound
    (by omega)
  obtain ⟨e, he⟩ := height_module_add_single_bound hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc bounded_by_divisor_span B ≤ bounded_by_divisor_span (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (bounded_by_divisor_span E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = bounded_by_divisor_span E ⊔ Submodule.span k ((insert e s : Finset _) : Set (valuation_subring_data_reduced_basis_valuation k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem exists_upper_bound_in_family (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ finite_support_valuations_span k F) (B : divisor_data k F) :
    ∃ B₁ : divisor_data k F, B ≤ B₁ ∧ α ∈ bounded_by_divisor_span B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : valuation_subring_data_reduced_basis_valuation k F => max 0 (-(P.to_fin_conversion (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.upper_tail_sup 0 (x P)
      rintro (h | h)
      · rw [h, P.valuation_alt_zero_maps_to_zero] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation k F => max 0 (-(P.to_fin_conversion (x P))), le_sup_left, ?_⟩
    rw [mem_height_module_iff hM hA hC]
    intro P
    have hB : max 0 (-(P.to_fin_conversion (x P))) ≤ (B ⊔ divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation k F =>
        max 0 (-(P.to_fin_conversion (x P)))) P := by
      rw [Finsupp.sup_apply, divisor_data.finite_support_sum_eval _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.to_fin_conversion (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (height_module_monotone le_sup_left hx) (height_module_monotone le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem quotient_finite_dim_from_comap {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have existence_of_differentiable_determinant_function : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ existence_of_differentiable_determinant_function.symm).trans f.quotKerEquivRange).symm

private theorem membership_in_join_under_rank_bound (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (hP : valuation_surjective_reduced_basis_valuation) (hI : valuation_ring_membership_char) (hL : valuation_ring_finite_dimensional) {B B₁ : divisor_data k F} (h_lin_form_bound : B ≤ B₁)
    (total_coeff_degree : (B₁ - B).degree_2 ≤ (Module.finrank k (bounded_element_submodule k B₁) : ℤ) - Module.finrank k (bounded_element_submodule k B))
    {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ bounded_by_divisor_span B₁) : α ∈ bounded_by_divisor_span B ⊔ const_map_witt_vector_valuation_filtration_2 k F := by
  obtain ⟨s, hs, hle⟩ := height_module_difference_finite_rank hM hA hC hV hP _ B B₁ h_lin_form_bound
    (Int.toNat_of_nonneg (derivation_nonneg (sub_nonneg.mpr h_lin_form_bound))).symm
  let c : F →ₗ[k] (valuation_subring_data_reduced_basis_valuation k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (valuation_subring_data_reduced_basis_valuation k F → F))).map (bounded_by_divisor_span B).mkQ
  have hT : ∀ x ∈ bounded_by_divisor_span B₁, (bounded_by_divisor_span B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (bounded_by_divisor_span B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have h_nonvanishing_14 : ∀ (D : divisor_data k F) (f : F), c f ∈ bounded_by_divisor_span D ↔ f ∈ bounded_element_submodule k D := by
    intro D f
    rw [mem_height_module_iff hM hA hC, hI k F]
    rfl
  let ψ : bounded_element_submodule k B₁ →ₗ[k] (valuation_subring_data_reduced_basis_valuation k F → F) ⧸ bounded_by_divisor_span B := (bounded_by_divisor_span B).mkQ ∘ₗ c ∘ₗ (bounded_element_submodule k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((h_nonvanishing_14 B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have existence_of_differentiable_determinant_function : (LinearMap.ker ψ).map (bounded_element_submodule k B₁).subtype ≤ bounded_element_submodule k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (bounded_by_divisor_span B).mkQ (c f) = 0 := hf
    exact (h_nonvanishing_14 B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have kernel_bound := Submodule.finrank_mono existence_of_differentiable_determinant_function
  rw [Submodule.finrank_map_subtype_eq] at kernel_bound
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have h_t_upper_bound : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (bounded_by_divisor_span B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ bounded_by_divisor_span B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (bounded_by_divisor_span B).mkQ (c f) = (bounded_by_divisor_span B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem main_implication_chain_result_4 : implication_chain_thirteen_props := by
  intro hAI h_smul_collinear hL matrix_reduction _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := h_smul_collinear k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : divisor_data k F, z = E.degree_2 + 1 - Module.finrank k (bounded_element_submodule k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have h_base_case_2 : ∀ B, B₀ ≤ B → (Module.finrank k (bounded_element_submodule k B) : ℤ) = B.degree_2 + 1 - g := by
    intro B hB
    have h1 := matrix_reduction k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [divisor_data.degree_sub] at h1
    omega
  have h_homogeneous_in_set : ∀ B, B₀ ≤ B → finite_support_valuations_span k F ≤ bounded_by_divisor_span B ⊔ const_map_witt_vector_valuation_filtration_2 k F := by
    intro B hB α hα
    obtain ⟨B₁, h_upper_bound_7, hα₁⟩ := exists_upper_bound_in_family hM hA hC hα B
    refine membership_in_join_under_rank_bound hM hA hC hV hP hI hL h_upper_bound_7 ?_ hα₁
    have := h_base_case_2 B hB
    have := h_base_case_2 B₁ (hB.trans h_upper_bound_7)
    rw [divisor_data.degree_sub]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := height_module_difference_finite_rank hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (derivation_nonneg (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (principal_divisor_class_type k E) := by
    have h : finite_support_valuations_span k F ≤ (bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F) ⊔ Submodule.span k (s : Set (valuation_subring_data_reduced_basis_valuation k F → F)) :=
      (h_homogeneous_in_set _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact quotient_finite_dim_from_comap h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have house_zero_eq_zero_house_function_and_theta_polynomials : principal_divisor_class_rank k (E ⊔ B₀) = 0 := by
    unfold principal_divisor_class_rank
    have htop := Submodule.comap_subtype_eq_top.mpr (h_homogeneous_in_set (E ⊔ B₀) le_sup_right)
    have : Subsingleton (principal_divisor_class_type k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := h_base_case_2 (E ⊔ B₀) le_sup_right
  rw [divisor_data.degree_sub, house_zero_eq_zero_house_function_and_theta_polynomials] at hidx
  push_cast at hidx
  omega

end bounded_height_framework.reduced_basis_valuation
