module
public import Proofs.finsupp_weight_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def dual_coefficient_eval (I : grid_index_type dep) : filtration_dual p dep K N := (lcoeff K I).comp (filtration_submodule_graded_ideal_witt_constructions p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dual_coefficient_eval_apply (I : grid_index_type dep) (Q : filtration_submodule_graded_ideal_witt_constructions p dep K N) : dual_coefficient_eval p K N I Q = (Q : computable_with_exp_bound K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_membership_teichmuller_coefficient_annihilator {M : Submodule K (computable_with_exp_bound K dep)} {φ : filtration_dual p dep K N} :
    φ ∈ dual_annihilator_of_submodule p dep K N M ↔ ∀ Q : filtration_submodule_graded_ideal_witt_constructions p dep K N, (Q : computable_with_exp_bound K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_in_truncated_poly {I : grid_index_type dep} (hI : max_fiber_cardinality p 1 I < N) : (monomial I 1 : computable_with_exp_bound K dep) ∈ filtration_submodule_graded_ideal_witt_constructions p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem finite_weight_below_bound (N : ℝ) : {I : grid_index_type dep | max_fiber_cardinality p 1 I < N}.Finite :=
  (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) N).subset fun a (h : max_fiber_cardinality p 1 a < N) => (h.le : max_fiber_cardinality p 1 a ≤ N)

omit [DecidableEq ι] in
theorem dual_basis_decomposition_teichmuller_coefficient_annihilator (φ : filtration_dual p dep K N) :
    φ = ∑ I ∈ (finite_weight_below_bound (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_in_truncated_poly ((finite_weight_below_bound N).mem_toFinset.1 I.2)⟩ • dual_coefficient_eval p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (finite_weight_below_bound (p := p) (dep := dep) N).toFinset.attach,
      (Q : computable_with_exp_bound K dep).coeff I.1 • (⟨monomial I.1 1, monomial_in_truncated_poly ((finite_weight_below_bound N).mem_toFinset.1 I.2)⟩ :
        filtration_submodule_graded_ideal_witt_constructions p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : computable_with_exp_bound K dep).coeff I) : computable_with_exp_bound K dep)]
    conv_lhs => rw [(Q : computable_with_exp_bound K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (mem_open_sublevel_iff.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dual_coefficient_eval_apply, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem annihilator_of_restrict_support (U : Set (grid_index_type dep)) :
    dual_annihilator_of_submodule p dep K N (restrictSupport K U) = Submodule.span K (dual_coefficient_eval p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [dual_basis_decomposition_teichmuller_coefficient_annihilator φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [annihilator_membership_teichmuller_coefficient_annihilator.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => ?_
    rw [dual_coefficient_eval_apply]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_of_large_support_is_bot : dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => annihilator_membership_teichmuller_coefficient_annihilator.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem annihilator_of_small_support_is_top : dual_annihilator_of_submodule p dep K N (weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (mem_open_sublevel_iff.1 Q.2 a ha) (not_lt.2 (mem_closed_superlevel_iff.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dual_map_annihilator_comap {u u' : Module.End K (filtration_submodule_graded_ideal_witt_constructions p dep K N)} {g : computable_with_exp_bound K dep →ₗ[K] computable_with_exp_bound K dep}
    (hu : ∀ Q, (u Q : computable_with_exp_bound K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (computable_with_exp_bound K dep)) :
    (dual_annihilator_of_submodule p dep K N M).map u.dualMap = dual_annihilator_of_submodule p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => annihilator_membership_teichmuller_coefficient_annihilator.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => annihilator_membership_teichmuller_coefficient_annihilator.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def exists_val_separator (p : ℕ) (a : grid_index_type dep) : ι → ℕ := predicate_closed_under_iterate p (a.mapDomain reversed_filtration)

variable (p dep) in
def weight_value (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem weight_equals_digit_sum (ω : ι → ℝ) (a : grid_index_type dep) : max_fiber_cardinality p ω a = weight_value p dep ω (predicate_closed_under_iterate p a) := weighted_sum_fintype_formula ω a

omit [Fintype ι] [DecidableEq ι] in
theorem map_domain_involution (a : grid_index_type dep) : (a.mapDomain (reversed_filtration (dep := dep))).mapDomain reversed_filtration = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (reversed_filtration ∘ reversed_filtration : tree_node_tree_pullback_submodule dep → tree_node_tree_pullback_submodule dep) = id := funext dep_pair_involution
  rw [this, Finsupp.mapDomain_id]

theorem weight_via_digit_sequence (ω : ι → ℝ) (a : grid_index_type dep) : weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = weight_value p dep ω (exists_val_separator p a) := by
  rw [exists_val_separator, ← weight_equals_digit_sum, ← weight_involution_equiv, map_domain_involution]

omit [Fact p.Prime] [Fintype ι] in
theorem map_additive_on_ideal (a b : grid_index_type dep) : predicate_closed_under_iterate p (a + b) = predicate_closed_under_iterate p a + predicate_closed_under_iterate p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem weight_zero_is_zero : predicate_closed_under_iterate p (0 : grid_index_type dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem map_single_ideal (v : tree_node_tree_pullback_submodule dep) (s : ℕ) : predicate_closed_under_iterate p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [predicate_closed_under_iterate, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem weight_additive_teichmuller_coefficient_annihilator (a b : grid_index_type dep) : exists_val_separator p (a + b) = exists_val_separator p a + exists_val_separator p b := by
  rw [exists_val_separator, Finsupp.mapDomain_add, map_additive_on_ideal, exists_val_separator, exists_val_separator]

omit [Fact p.Prime] [Fintype ι] in
theorem weight2_zero_is_zero : exists_val_separator p (0 : grid_index_type dep) = 0 := by
  rw [exists_val_separator, Finsupp.mapDomain_zero, weight_zero_is_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem weight2_single_finsupp (v : tree_node_tree_pullback_submodule dep) (s : ℕ) :
    exists_val_separator p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (reversed_filtration v).1.2 * s) := by
  rw [exists_val_separator, Finsupp.mapDomain_single, map_single_ideal]
  rfl

omit [DecidableEq ι] in
theorem bounded_weight_set_finite_teichmuller_coefficient_annihilator (N : ℝ) : {a : grid_index_type dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}.Finite := by
  refine ((finite_weight_below_bound (p := p) (dep := dep) N).image (Finsupp.mapDomain reversed_filtration)).subset fun a ha => ?_
  refine ⟨a.mapDomain reversed_filtration, ?_, map_domain_involution a⟩
  rwa [Set.mem_ofPred_eq, ← weight_involution_equiv, map_domain_involution]

omit [DecidableEq ι] in
theorem bounded_weight_module_finite (N : ℝ) : Module.Finite K (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) :=
  have := (bounded_weight_set_finite_teichmuller_coefficient_annihilator (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem bounded_weight_finrank_eq (N : ℝ) : Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) = Module.finrank K (filtration_dual p dep K N) := by
  rw [finrank_bounded_alt_eq_ncard]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem kernel_of_weight_map (π : computable_with_exp_bound K dep →ₗ[K] filtration_dual p dep K N) (hlt : (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N).map π = ⊤)
    (independent_on_Z : (weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N).map π = ⊥) : LinearMap.ker π = weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N := by
  classical
  have hle : weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 independent_on_Z
  refine le_antisymm (fun φ hφ => ?_) hle
  have := bounded_weight_module_finite (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (bounded_weight_finrank_eq N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N ⊔ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N = ⊤ := by
    rw [weight_lt_submodule_graded_ideal_witt_constructions_3, weight_ge_submodule_graded_ideal_witt_constructions_3, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
