module
public import Proofs.weight_bound_finitely_supported

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def compose_single (I : spanning_communicator_condition dep) : filtration_dual p dep K N := (lcoeff K I).comp (forall_D_t_T_o_m_x_R p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dual_coefficient_eval_apply (I : spanning_communicator_condition dep) (Q : forall_D_t_T_o_m_x_R p dep K N) : compose_single p K N I Q = (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_membership_teichmuller_coefficient_annihilator {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {φ : filtration_dual p dep K N} :
    φ ∈ dual_annihilator_of_submodule p dep K N M ↔ ∀ Q : forall_D_t_T_o_m_x_R p dep K N, (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_in_basis_set {I : spanning_communicator_condition dep} (hI : degree_2 p 1 I < N) :
    (monomial I 1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ forall_D_t_T_o_m_x_R p dep K N := by
  simp [weight_lt_submodule_graded_ideal_witt_constructions_2, hI]

omit [DecidableEq ι] in
theorem finite_weight_sublevel_set (N : ℝ) : {I : spanning_communicator_condition dep | degree_2 p 1 I < N}.Finite :=
  (sublevel_set_finite_graded_ideal_witt_constructions_4 (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem basis_restrict_support_is_monomial_teichmuller_coefficient_annihilator (s : Set (spanning_communicator_condition dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : spanning_communicator_condition dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem expand_element_as_monomial_basis_sum (φ : filtration_dual p dep K N) :
    φ = ∑ I ∈ (finite_weight_sublevel_set (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_in_basis_set ((finite_weight_sublevel_set N).mem_toFinset.1 I.2)⟩ •
        compose_single p K N I.1 := by
  classical
  let b : Module.Basis {a : spanning_communicator_condition dep | degree_2 p 1 a < N} K (forall_D_t_T_o_m_x_R p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have left_kernel_of_one_minus_eps : b J = ⟨monomial J.1 1, monomial_in_basis_set J.2⟩ :=
    Subtype.ext (basis_restrict_support_is_monomial_teichmuller_coefficient_annihilator _ J)
  rw [left_kernel_of_one_minus_eps]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (finite_weight_sublevel_set N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [dual_coefficient_eval_apply]
  · intro I _ hI
    simp [dual_coefficient_eval_apply, coeff_monomial, show ¬(J : spanning_communicator_condition dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem restrict_support_eq_span_of_complement (U : Set (spanning_communicator_condition dep)) :
    dual_annihilator_of_submodule p dep K N (restrictSupport K U) = Submodule.span K (compose_single p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [expand_element_as_monomial_basis_sum φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [annihilator_membership_teichmuller_coefficient_annihilator.1 hφ ⟨monomial I.1 1, monomial_in_basis_set ((finite_weight_sublevel_set N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem restrict_support_empty_is_bot : dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => annihilator_membership_teichmuller_coefficient_annihilator.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_full_is_top : dual_annihilator_of_submodule p dep K N (weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => ?_
  have h0 : (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (mem_open_sublevel_iff.1 Q.2 a ha) (mem_closed_superlevel_iff.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem restrict_support_map_dual_map {u u' : Module.End K (forall_D_t_T_o_m_x_R p dep K N)} {g : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₗ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hu : ∀ Q, (u Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) :
    (dual_annihilator_of_submodule p dep K N M).map u.dualMap = dual_annihilator_of_submodule p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => annihilator_membership_teichmuller_coefficient_annihilator.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', annihilator_membership_teichmuller_coefficient_annihilator.2 fun Q hQ => annihilator_membership_teichmuller_coefficient_annihilator.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def exists_val_separator (p : ℕ) (a : spanning_communicator_condition dep) : ι → ℕ := iterated_power_tower_bounded_height_finiteness p (a.mapDomain reversed_projection)

variable (p dep) in
def weight_value (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem weight_equals_digit_sum (ω : ι → ℝ) (a : spanning_communicator_condition dep) : degree_2 p ω a = weight_value p dep ω (iterated_power_tower_bounded_height_finiteness p a) := weight_one_eval_formula ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_involutive (a : spanning_communicator_condition dep) : (a.mapDomain (reversed_projection (dep := dep))).mapDomain reversed_projection = a := by
  rw [← Finsupp.mapDomain_comp, show (reversed_projection ∘ reversed_projection : tree_node_tree_pullback_submodule dep → tree_node_tree_pullback_submodule dep) = id from funext decrement_second_component_involutive,
    Finsupp.mapDomain_id]

theorem eq_composition_teichmuller_coefficient_annihilator (ω : ι → ℝ) (a : spanning_communicator_condition dep) : weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = weight_value p dep ω (exists_val_separator p a) :=
  (congrArg (weighted_finsupp_weight_graded_ideal_witt_constructions p ω) (mapDomain_involutive a)).symm.trans
    ((weight_mapDomain_decrement_identity ω _).trans (weight_equals_digit_sum ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem map_additivity_witt_vector_filtration_construction (a b : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (a + b) = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem map_zero_witt_vector_filtration_construction : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_map_single (v : tree_node_tree_pullback_submodule dep) (s : ℕ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem additive_teichmuller_coefficient_annihilator_3 (a b : spanning_communicator_condition dep) : exists_val_separator p (a + b) = exists_val_separator p a + exists_val_separator p b := by
  simp only [exists_val_separator, Finsupp.mapDomain_add, map_additivity_witt_vector_filtration_construction]

omit [Fact p.Prime] [Fintype ι] in
theorem zero_teichmuller_coefficient_annihilator_3 : exists_val_separator p (0 : spanning_communicator_condition dep) = 0 := by
  simp only [exists_val_separator, Finsupp.mapDomain_zero, map_zero_witt_vector_filtration_construction]

omit [Fact p.Prime] [Fintype ι] in
theorem single_teichmuller_coefficient_annihilator_3 (v : tree_node_tree_pullback_submodule dep) (s : ℕ) :
    exists_val_separator p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (reversed_projection v).1.2 * s) :=
  (congrArg (iterated_power_tower_bounded_height_finiteness p) (Finsupp.mapDomain_single (f := reversed_projection))).trans (finsupp_map_single _ _)

omit [DecidableEq ι] in
theorem sublevel_set_finite_teichmuller_coefficient_annihilator (N : ℝ) : {a : spanning_communicator_condition dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (reversed_projection (dep := dep)) : spanning_communicator_condition dep → spanning_communicator_condition dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain reversed_projection) mapDomain_involutive
  refine ((finite_weight_sublevel_set (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← weight_mapDomain_decrement_identity, mapDomain_involutive]
  exact ha

omit [DecidableEq ι] in
theorem module_finite_x (N : ℝ) : Module.Finite K (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) := by
  rw [weight_lt_submodule_graded_ideal_witt_constructions_3, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((sublevel_set_finite_teichmuller_coefficient_annihilator N).image _)

theorem finrank_eq_2 (N : ℝ) :
    Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) = Module.finrank K (filtration_dual p dep K N) := by
  rw [finrank_filtration_dual_eq_ncard]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem ker_eq_submodule_given_map_conditions (π : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₗ[K] filtration_dual p dep K N) (hlt : (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N).map π = ⊤)
    (independent_on_Z : (weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N).map π = ⊥) : LinearMap.ker π = weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N := by
  classical
  have := module_finite_x (p := p) (dep := dep) (K := K) N
  have hle : weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 independent_on_Z
  have hinj : Function.Injective (π.domRestrict (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_2 N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N ⊔ weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [weight_lt_submodule_graded_ideal_witt_constructions_3, ha])
    · exact Submodule.mem_sup_left (by simp [weight_ge_submodule_graded_ideal_witt_constructions_3, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
