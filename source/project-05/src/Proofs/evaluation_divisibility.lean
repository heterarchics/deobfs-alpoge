module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.valuation_ring_hom_properties_5
public import Proofs.fast_growing_iterate_bounds
public import Proofs.derivation_span_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (var_selector)
open Fintype (card)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : bounded_height_number_field_structure g P)
    (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb hg, he⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y 1 := by
  classical
  have kernel_nonzero : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg kernel_nonzero, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair kernel_nonzero, hc, hc, if_pos rfl, if_neg kernel_nonzero.symm, if_neg kernel_nonzero, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem if_then_else {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : bounded_dependence_with_constant g y (if p then 1 else 0) := by
  split_ifs
  exacts [base_case_schanuel_main_existence y hg, divisibility_at_zero_divisibility_degree_wronskian_bound y hg]

private theorem degree_bound_from_divisibility {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (h : X.size_bound_class g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem divisibility_implies_g_one {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (h : X.size_bound_class g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (degree_bound_from_divisibility h)

private theorem vanishing_derivation_in_span (expansion : derivation_span_by_transcendence_basis) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem linear_independent_X (X : filtration_data_structure_submodule_filtration_floor_decomposition) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [derivation_sum_apply_ultrafilter_height_main_assembly, X.dual] using h

private theorem derivations_span_property (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) : X.vertical_independent g X.D :=
  ⟨X.vertical, linear_independent_X X, fun a i => by
    rw [X.dual]
    exact if_then_else _ (divisibility_implies_g_one hX i) _⟩

private theorem exists_relation_preserving_map (expansion : derivation_span_by_transcendence_basis) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (h_vanishing_3 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (boolean_component_weight : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := boolean_component_weight.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have product_valuation_bound_relation_valuation_construction := hs.subset_span_extend hst
  have lin_indep_witness := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have h_theta_zero : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact vanishing_derivation_in_span expansion X (h_vanishing_3 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have h_finrank_pos : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using h_finrank_pos
  have pairing_eval : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (boolean_component_weight.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    lin_indep_witness.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => h_theta_zero (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [pairing_eval]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (product_valuation_bound_relation_valuation_construction (Or.inr hy))

private theorem coefficients_vanishing_imply_zero (expansion : derivation_span_by_transcendence_basis) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (h_deformation : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, h_deformation]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have exp_nilpotent_intertiner : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [exp_nilpotent_intertiner k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X')

private theorem derivation_action_on_embedding (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem derivation_commutes_with_embedding_nullstellensatz_lift_framework (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [derivation_action_on_embedding ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem derivation_vanishes_on_extra_generators (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [derivation_action_on_embedding ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem lift_explicit_formula (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, derivation_sum_apply_ultrafilter_height_main_assembly, Derivation.smul_apply, smul_eq_mul]

private theorem lift_vanishes_on_kappa_nullstellensatz_lift_framework_2 (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [lift_explicit_formula]
  simp [X'.vertical _ x hx]

private theorem lift_on_image_of_j (expansion : derivation_span_by_transcendence_basis) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [lift_explicit_formula]
  simp_rw [derivation_commutes_with_embedding_nullstellensatz_lift_framework ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem lift_on_T_of_e (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [lift_explicit_formula]
  simp [X'.dual]

private theorem lift_on_T_not_in_image (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [lift_explicit_formula]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem derivation_in_span_of_D (expansion : derivation_span_by_transcendence_basis) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem ht_one_eq_one (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 1 = 1 := by
  cases w <;> simp [weighted_norm_adelic_transcendence_setup]

private theorem ht_nonneg_on_rationals_derivation_lift_properties_3 (x : ℚ) : 0 ≤ ht x := by
  unfold diophantine_approximation_height_bounds.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem mono_exponent_x {Y : filtration_data_structure_submodule_filtration_floor_decomposition} {g e e' : ℕ} {J : ℝ} (h : Y.valuation_compatibility_state_machine_expansion g e J) (he : e' ≤ e) :
    Y.valuation_compatibility_state_machine_expansion g e' J := by
  obtain ⟨hs, hT, ⟨left_kernel_of_one_minus_eps, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) left_kernel_of_one_minus_eps, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (evaluation_divisibility_monotone hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (ht_nonneg_on_rationals_derivation_lift_properties_3 _)

private abbrev complement_index_type_nullstellensatz_lift_framework_3 : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def derivations_from_lift_and_D {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def derivations_extended_family {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (derivations_from_lift_and_D ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem lift_preservation_property_assertion : prop_lift_preservation_c := by
  intro expansion ext approx_main_derivation G G' hGG' f_is_additive bounded_length_list_set prop_lift_pres_b quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' h_log_height_nonneg_4
    mono_exponent_proof hΦ diagonalize_cover_result h_eps_bound_2 boolean_component_weight hv' hP
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have h_dim_bound_8 : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.valuation_compatibility_state_machine_expansion g (G g) J := mono_exponent_x h_log_height_nonneg_4 (h_dim_bound_8 g)
  have hX' : X'.valuation_compatibility_state_machine_expansion g' (G g') J := mono_exponent_x mono_exponent_proof (h_dim_bound_8 g')
  obtain ⟨μ, _, ι, hli, h_deformation⟩ := exists_relation_preserving_map expansion X boolean_component_weight.1 boolean_component_weight.2.1
  have elim_eq_zero : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [boolean_component_weight.1 a, X.vertical _]
  have h_admissible_data : X.vertical_independent g (Sum.elim v (X.D ∘ ι)) := ⟨elim_eq_zero, hli, by
    rintro (a | b) i
    · exact boolean_component_weight.2.2 a i
    · show bounded_dependence_with_constant g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact if_then_else _ (divisibility_implies_g_one hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => lift_on_image_of_j ε expansion ext (boolean_component_weight.1 a) y
  have f1 : ∀ a y, derivations_extended_family ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : complement_index_type_nullstellensatz_lift_framework_3 ε) y, derivations_extended_family ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    derivation_vanishes_on_extra_generators ε ext i.2 y
  have parametric_hypotheses_imply_cardinality_bound : ∀ b y, derivations_extended_family ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    derivation_commutes_with_embedding_nullstellensatz_lift_framework ε ext (ι b) y
  have h_derivations_zero : ∀ k, ∀ x ∈ X'.κ, derivations_extended_family ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [lift_vanishes_on_kappa_nullstellensatz_lift_framework_2 ε _, X'.vertical _, X'.vertical _]
  have h_derivations_lin_indep : LinearIndependent X'.K (derivations_extended_family ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : complement_index_type_nullstellensatz_lift_framework_3 ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, derivations_extended_family ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => lift_on_T_not_in_image ε (v a) i.2
      have e2 : ∀ k : complement_index_type_nullstellensatz_lift_framework_3 ε, derivations_extended_family ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have eval_rename_sum_inr_eq_aeval_map : ∀ b, derivations_extended_family ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [derivation_sum_apply_ultrafilter_height_main_assembly, Fintype.sum_sum_type, e1, e2, eval_rename_sum_inr_eq_aeval_map] using h
    have h_prod_bound_2 : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine coefficients_vanishing_imply_zero expansion X ε.j _ hli elim_eq_zero h_deformation _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, derivation_sum_apply_ultrafilter_height_main_assembly, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have ceiling_quotient_formula : ∑ a, c (.inl (.inl a)) * derivations_extended_family ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have degree_formula_local_embedding_approximation : ∑ i, c (.inl (.inr i)) * derivations_extended_family ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have unit_shift_lemma : ∑ b, c (.inr b) * derivations_extended_family ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [parametric_hypotheses_imply_cardinality_bound]
      rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun h_prod_bound_2 (.inl a)
    · exact hnew i
    · exact congrFun h_prod_bound_2 (.inr b)
  have bounded_dependence_8 : ∀ k i, bounded_dependence_with_constant g' X'.y (derivations_extended_family ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show bounded_dependence_with_constant g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [lift_on_T_of_e]
        exact evaluation_divisibility_monotone (ε.size g _ (boolean_component_weight.2.2 a l)) hgg'
      · push_neg at hi
        rw [lift_on_T_not_in_image ε _ hi]
        exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (divisibility_implies_g_one hX'.1 i)
    · show bounded_dependence_with_constant g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact if_then_else _ (divisibility_implies_g_one hX'.1 i) _
    · show bounded_dependence_with_constant g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact if_then_else _ (divisibility_implies_g_one hX'.1 i) _
  have admissible_data : X'.vertical_independent g' (derivations_extended_family ε v ι) := ⟨h_derivations_zero, h_derivations_lin_indep, bounded_dependence_8⟩
  have admissible_linear_rec : X'.vertical_independent g' (derivations_from_lift_and_D ε v) :=
    ⟨fun k => h_derivations_zero (.inl k), h_derivations_lin_indep.comp Sum.inl Sum.inl_injective, fun k => bounded_dependence_8 (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (derivations_from_lift_and_D ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : complement_index_type_nullstellensatz_lift_framework_3 ε => X'.D i.1) := by
        refine derivation_in_span_of_D ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => lift_vanishes_on_kappa_nullstellensatz_lift_framework_2 ε (v a) x hx
          simp [derivation_sum_apply_ultrafilter_height_main_assembly, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, derivation_sum_apply_ultrafilter_height_main_assembly, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : complement_index_type_nullstellensatz_lift_framework_3 ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (derivations_from_lift_and_D ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (derivations_from_lift_and_D ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨lift_vanishes_on_kappa_nullstellensatz_lift_framework_2 ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [derivation_vanishes_on_extra_generators ε ext i.2]
        simp
  have det_diophantine : Submodule.span X'.K (Set.range (derivations_extended_family ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact vanishing_derivation_in_span expansion X' (h_derivations_zero k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have h_analytic_5 : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [h_deformation]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 h_analytic_5
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => derivations_extended_family ε v ι (.inl (.inl a))) fun b => derivations_extended_family ε v ι (.inr b)
        have bound_monotone_exponent : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, parametric_hypotheses_imply_cardinality_bound b y]
        have up_eq_zero : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [h_derivations_zero (.inl (.inl a)), h_derivations_zero (.inr b)]
        have h_up_in_span : ∀ k, up k ∈ Submodule.span X'.K (Set.range (derivations_extended_family ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : complement_index_type_nullstellensatz_lift_framework_3 ε => X'.D i.1) := by
          refine derivation_in_span_of_D ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => up_eq_zero k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, derivation_commutes_with_embedding_nullstellensatz_lift_framework ε ext, derivation_sum_apply_ultrafilter_height_main_assembly, ← hF,
              derivation_sum_apply_ultrafilter_height_main_assembly]
            simp [bound_monotone_exponent, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : complement_index_type_nullstellensatz_lift_framework_3 ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (derivations_extended_family ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (derivations_extended_family ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_up_in_span k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨obtain_second, h_lift_result_3, -, height_prop⟩ := prop_lift_pres_b X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ h_admissible_data
  obtain ⟨h_obtained_15, valuation_subring_cond, -, -⟩ := prop_lift_pres_b X E Φ g (Fin r) v J hX hΦ boolean_component_weight
  obtain ⟨pos_relrank_result, h_forall_finite_place, -, h_derivations_lift⟩ := prop_lift_pres_b X' E Φ' g' _ (derivations_from_lift_and_D ε v) J hX' diagonalize_cover_result admissible_linear_rec
  obtain ⟨h_main_obtain, h_weight_bound_14, -, h_derivations_extended⟩ := prop_lift_pres_b X' E Φ' g' _ (derivations_extended_family ε v ι) J hX' diagonalize_cover_result admissible_data
  have volume_bound_3 : X.atom_2 E Φ X.D = X.atom_2 E Φ (Sum.elim v (X.D ∘ ι)) :=
    height_prop (Fin X.s) X.D (derivations_span_property X hX.1) h_deformation.symm
  have lub_value_derivations_eq : X'.atom_2 E Φ' v' = X'.atom_2 E Φ' (derivations_from_lift_and_D ε v) := h_derivations_lift (Fin r') v' hv' hS2
  have h_lub_value : X'.atom_2 E Φ' X'.D = X'.atom_2 E Φ' (derivations_extended_family ε v ι) :=
    h_derivations_extended (Fin X'.s) X'.D (derivations_span_property X' hX'.1) det_diophantine.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : bounded_dependence_with_constant g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (evaluation_divisibility_monotone hxs (hG.lower_tail_sup g).le)
    let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : bounded_dependence_with_constant (G g) X.y x⁻¹ := (f_is_additive.1 B g x x hxs hxs).2.2.2.1
    have h_inv_f_in_a : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have complex_sign_to_zmod2 : X.z.val x ≠ 0 := by
      intro h0
      have h1 := valuation_preserves_multiplication_algebraic_independence_derivations_2 X.z hxA h_inv_f_in_a
      rw [mul_inv_cancel₀ hx0, valuation_preserves_one_algebraic_independence_derivations_2, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, complex_sign_to_zmod2, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((bounded_length_list_set X g _ _ hX.1 h_admissible_data).2.1 k x hxs)
    exact (valuation_map_respects_division X.z X.isLocal hk hxA complex_sign_to_zmod2).1
  set ceiling_of_N := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε) + card μ with h_n_inl
  have hloc : ∀ w, X.max_det_norm E Φ (Sum.elim v (X.D ∘ ι)) w * X'.max_det_norm E Φ' (derivations_from_lift_and_D ε v) w ≤
      defect_quantity (var_selector w) (G ceiling_of_N) * (X'.max_det_norm E Φ' (derivations_extended_family ε v ι) w * X.max_det_norm E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.valid_row_add_condition E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε) ⊕ μ → ℚ :=
      fun f => if X'.valid_row_add_condition E w f then X'.row (derivations_extended_family ε v ι) f else 0
    let m : Fin r → Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have cubic_diophantine_bound_for_helper_fn : ∀ f : ↥Φ, X'.valid_row_add_condition E w (ε.j f) ↔ X.valid_row_add_condition E w f := fun f => by
      unfold filtration_data_structure_submodule_filtration_floor_decomposition.valid_row_add_condition
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have height_bound_bilinear : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε) μ ℚ (var_selector w) A A'
      (fun f => ⟨ε.j f, h_eps_bound_2 f f.2⟩) m (obtain_second w).1 (h_main_obtain w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.valid_row_add_condition E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.valid_row_add_condition E w f then X'.row (derivations_from_lift_and_D ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.valid_row_add_condition E w f
      · rw [if_pos ((cubic_diophantine_bound_for_helper_fn f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := height_bound_bilinear f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [filtration_data_structure_submodule_filtration_floor_decomposition.row, f1, m] using h1
        · simp [filtration_data_structure_submodule_filtration_floor_decomposition.row, f2, m, valuation_zero_maps_zero]
      · rw [if_neg (mt (cubic_diophantine_bound_for_helper_fn f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.valid_row_add_condition E w f
      · rw [if_pos ((cubic_diophantine_bound_for_helper_fn f).2 hf), if_pos hf]
        have h1 := height_bound_bilinear f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [filtration_data_structure_submodule_filtration_floor_decomposition.row, parametric_hypotheses_imply_cardinality_bound] using h1
      · rw [if_neg (mt (cubic_diophantine_bound_for_helper_fn f).1 hf), if_neg hf]
        rfl
  obtain ⟨bilinear_form_add_left_pointwise_product_bilinear_shift, hsa⟩ := bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.derivation_span_transfer.log_product_finite_support_additivity (fun w => (obtain_second w).1) (fun w => (pos_relrank_result w).1) h_lift_result_3 h_forall_finite_place
  obtain ⟨hfa', h_g_le_a⟩ := bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.derivation_span_transfer.log_product_finite_support_additivity (fun w => (h_main_obtain w).1) (fun w => (h_obtained_15 w).1) h_weight_bound_14 valuation_subring_cond
  have hsum := approx_main_derivation
    (fun w => X.max_det_norm E Φ (Sum.elim v (X.D ∘ ι)) w * X'.max_det_norm E Φ' (derivations_from_lift_and_D ε v) w)
    (fun w => X'.max_det_norm E Φ' (derivations_extended_family ε v ι) w * X.max_det_norm E Φ v w) 0 (G ceiling_of_N) 0 1 one_ne_zero bilinear_form_add_left_pointwise_product_bilinear_shift hfa'
    fun w => ⟨mul_pos (obtain_second w).1 (pos_relrank_result w).1, mul_pos (h_main_obtain w).1 (h_obtained_15 w).1, by
      rw [ht_one_eq_one, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.atom_2 E Φ (Sum.elim v (X.D ∘ ι)) + X'.atom_2 E Φ' (derivations_from_lift_and_D ε v) ≤
      X'.atom_2 E Φ' (derivations_extended_family ε v ι) + X.atom_2 E Φ v + G ceiling_of_N := by
    rw [hsa, h_g_le_a] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have term_lvaetd := (bounded_length_list_set X g _ _ hX.1 h_admissible_data).1
  have card_infinite_place_le_rank := (bounded_length_list_set X' g' _ _ hX'.1 admissible_linear_rec).1
  have hs := degree_bound_from_divisibility hX.1
  have hs' := degree_bound_from_divisibility hX'.1
  have forall_degree_cond : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have h_card_bound_22 : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact diagonalize_cover_result.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at term_lvaetd
  have h_factorial_bound_2 : ceiling_of_N ≤ 4 * g' := by
    rw [h_n_inl, Fintype.card_fin]
    omega
  have hN : (G ceiling_of_N : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.entropy_subadditive (by have := hG.thousand_le_double_iterate g'; omega) (hG.le_iterate_self 2 g')
    have h5 : G ceiling_of_N ≤ G^[4] g' := (hG.1 h_factorial_bound_2).trans (hG.iterate_bound_apply_g h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.atom_2 E Φ X.D - X.atom_2 E Φ v ≤ X'.atom_2 E Φ' X'.D - X'.atom_2 E Φ' v' + G' g'
  rw [volume_bound_3, h_lub_value, lub_value_derivations_eq]
  linarith

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
