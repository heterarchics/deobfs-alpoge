module
public import Proofs.derivation_degree_bounds_2
public import Proofs.derivation_height_bound
public import Proofs.matrix_det_height_bounds
public import Proofs.derivation_lift_adjoin
public import Proofs.transcendence_basis_split
public import Proofs.derivation_coefficient_map_2
public import Proofs.fast_growing_iterate_bounds
public import Proofs.algebraic_independence_approx
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace transcendence_derivation_height

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def correction_matrix_entry (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem span_iff_correction_vanishes (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, correction_matrix_entry e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have is_homogeneous_2 : ∀ i, ∑ a, correction_matrix_entry e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [correction_matrix_entry, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [is_homogeneous_2, sub_eq_zero]
  constructor
  · intro h
    have boolean_component_weight : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [boolean_component_weight]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro boolean_component_weight
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 boolean_component_weight
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem adjoin_membership_transcendence_derivation_height (S : number_field_setup) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem span_decomposition_transcendence_derivation_height {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (boolean_component_weight : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction boolean_component_weight using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem derivation_basis_expansion_transcendence_derivation_height {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem idempotent_implies_bounded_dependence {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : bounded_dependence_with_constant n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((poly_variable_degree_bound _).mul (poly_variable_degree_bound _)).sub_2 ((poly_variable_degree_bound _).mono (by norm_num))).mono (by omega)

variable (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem derivation_component_equals_coefficient_map (hP : P.compatibility_condition_extension_data_boundedness ξ) (ho : S.ω.base_point_condition o ξ) (D : Derivation S.E Ω Ω) :
    S.derivation_component D P = derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ D := by
  funext a
  rw [number_field_setup.derivation_component, gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hP ho]
  rfl

theorem derivation_vanishes_iff_on_basis (hP : P.compatibility_condition_extension_data_boundedness ξ) (ho : S.ω.base_point_condition o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_deformation : ∀ v ∈ LinearMap.range (derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    determinant_height_bound (fun D : Derivation S.E Ω Ω => S.derivation_component D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.derivation_component D P) = ⇑(derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ) :=
    funext fun D => derivation_component_equals_coefficient_map S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine derivation_coefficient_map.derivation_vanishes_on_basis he hδ h_deformation D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := derivation_coefficient_map.derivation_preserves_span_derivation_coefficient_map he h_deformation D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem derivation_factors_through_algebra_map (hP : P.compatibility_condition_extension_data_boundedness ξ) (ho : S.ω.base_point_condition o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (boolean_component_weight : S.derivation_component D P = fun a => algebraMap S.E Ω (v a)) :
    determinant_height_bound (fun D : Derivation S.E Ω Ω => S.derivation_component D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.derivation_component D P) = ⇑(derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ) :=
    funext fun D => derivation_component_equals_coefficient_map S hP ho D
  rw [hw, derivation_coefficient_map.iff_image_closed S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← derivation_component_equals_coefficient_map S hP ho, boolean_component_weight, map_zero]
  simp

theorem derivation_preserves_adjoin_transcendence_derivation_height (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end transcendence_derivation_height

open transcendence_derivation_height in
theorem main_result_step_conditional : transcendence_derivation_height := by
  classical
  intro hCK G G' left_kernel_of_one_minus_eps h_left_kernel_2 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, matrix_step_data, -⟩ := id hS
  have hr : S.r + 1 ≤ g := matrix_step_data.2.2.2.1
  have h_remainder_13 : S.ω.g ≤ g := matrix_step_data.2.2.2.2.2.1
  have hL : size_bound_class.entropy_admissibility G := h_left_kernel_2.1
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have h_inj_result : Lift G G' := left_kernel_of_one_minus_eps.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => h_inj_result.le hx.le hk
  have bound_monotone_exponent : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.iterate_growth_bound_growing_function_iteration_bounds 1 g).trans (hG.lift_iterate_monotone hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.le_iterate_self k g
  obtain ⟨hch, height_bound_6, -, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have a_mem_q : IsTranscendenceBasis ℚ (fun t : T => ξ t) := transcendence_basis_algebraic_extension hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := a_mem_q.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_theta_in_k0 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_xi_in_k0 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.grows_at_least_b_plus_two g; omega
  obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := Ω) hT
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ bounded_dependence_with_constant (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine derivation_preserves_field_and_degree_bound hL hy₁ (g := G g) (bound_monotone_exponent 1 le_rfl (by omega)) K0 (fun s => h_xi_in_k0 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_xi_in_k0 l) ((log_height_upper_bound_height_bounds_and_monotonicity l).mono (hG.lower_tail_sup g).le)
    show b t (ξ s) ∈ K0 ∧ bounded_dependence_with_constant (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, idempotent_implies_bounded_dependence _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, idempotent_implies_bounded_dependence _ hg3 (mul_zero 0)⟩
  let psi_beta := derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ
  have h_tuple_eq_2 : ∀ D, S.derivation_component D P = psi_beta D := derivation_component_equals_coefficient_map S height_bound_6 hch
  have hV₁ : ∀ (t : T) a, S.derivation_component (b t) P a ∈ K0 ∧
      bounded_dependence_with_constant (G^[2] (G (G g))) (fun t : T => ξ t) (S.derivation_component (b t) P a) := by
    intro t a
    have h := derivative_preserves_height_bound_transcendence_derivation_height hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_theta_in_k0 o ξ
      (fun l => ⟨h_xi_in_k0 l, (log_height_upper_bound_height_bounds_and_monotonicity l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_tuple_eq_2]
    exact h
  have derivation_basis_eq : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => derivation_basis_expansion_transcendence_derivation_height hT (fun t => b t) hb D
  have hrange : LinearMap.range psi_beta = Submodule.span Ω (Set.range fun (t : T) a => S.derivation_component (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [derivation_basis_eq D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_tuple_eq_2]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_tuple_eq_2]⟩
  obtain ⟨q, e, σ, he, hδ, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range psi_beta)
  obtain ⟨hc, hY⟩ := dual_basis_height_bound_transcendence_derivation_height hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.derivation_component (b t) P a) (bound_monotone_exponent 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v boolean_component_weight => homogeneous_submodule_as_span v (by rw [hrange]; exact boolean_component_weight))
  obtain ⟨A, T', h_mul_eq_smul, hcard, hB, halg⟩ :=
    split_transcendence_basis (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T a_mem_q
  let a := A.card
  let equiv_fin_map : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen equiv_fin_map = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range equiv_fin_map) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_algebraic_independence : ∀ s a', IsAlgebraic (gen equiv_fin_map) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_forall_b_y : ∀ D : Derivation S.E Ω Ω, (∀ i, D (equiv_fin_map i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D.restrictScalars ℚ) (S := Set.range equiv_fin_map)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (h_algebraic_independence s a')
  have h_threshold : ∀ D : Derivation S.E Ω Ω,
      determinant_height_bound (fun D : Derivation S.E Ω Ω => S.derivation_component D P) D ↔ ∀ i, D (equiv_fin_map i) = 0 := by
    intro D
    rw [derivation_vanishes_iff_on_basis S height_bound_6 hch e σ he hδ homogeneous_submodule_as_span D]
    exact ⟨fun h i => h _ _, h_forall_b_y D⟩
  have h_exists_16 : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen equiv_fin_map) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen equiv_fin_map) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen equiv_fin_map) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen equiv_fin_map) Ω).toSubfield.toIntermediateField h_exists_16
  have h_is_algebraic_2 : ∀ x, x ∈ C ↔ IsAlgebraic (gen equiv_fin_map) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨equiv_fin_map i, (h_is_algebraic_2 _).2 (isAlgebraic_algebraMap
    (⟨equiv_fin_map i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen equiv_fin_map))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim equiv_fin_map fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim equiv_fin_map fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have h_card_eq_4 : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have h_card_bound_39 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have bounded_dep_iter7 : ∀ l, bounded_dependence_with_constant (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : size_bound_class.non_indep_bounded_is_small G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨bound_monotone_exponent 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact bound_monotone_exponent 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (log_height_upper_bound_height_bounds_and_monotonicity l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (log_height_upper_bound_height_bounds_and_monotonicity t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (K := Ω) hB'
  have h_beta_prop : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := S.E) (K := Ω) (β j) (h_beta_prop j)
  have h_derivation_sum_2 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (equiv_fin_map i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := derivation_basis_expansion_transcendence_derivation_height hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have h_delta_pairing : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have h_y2_in_k0 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact h_xi_in_k0 _
  let n₂ := G (G^[7] g)
  have h_g_le_n2 : g ≤ n₂ := hgk 8
  have h_n2_lower_bound : 3 ≤ n₂ := hg3.trans (hG.lift_iterate_monotone (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ bounded_dependence_with_constant (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine derivation_preserves_field_and_degree_bound hL hy₂ (g := n₂) (h_card_bound_39.trans (by omega)) K0 h_y2_in_k0 (β (Sum.inr t))
      (fun j => ?_) (h_xi_in_k0 l) (bounded_dep_iter7 l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, idempotent_implies_bounded_dependence _ h_n2_lower_bound (mul_one 1)⟩
    · exact ⟨zero_mem _, idempotent_implies_bounded_dependence _ h_n2_lower_bound (mul_zero 0)⟩
  have h_t_prime_bound : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at h_card_bound_39
    omega
  have hV₂ : ∀ (t : T') a, S.derivation_component (b₂ (Sum.inr t)) P a ∈ K0 ∧
      bounded_dependence_with_constant (G^[2] (G n₂)) y₂ (S.derivation_component (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := derivative_preserves_height_bound_transcendence_derivation_height hL hG S hS hy₂ (m := G n₂) (h_g_le_n2.trans (hG.lower_tail_sup _).le) K0 h_theta_in_k0 o ξ
      (fun l => ⟨h_xi_in_k0 l, (bounded_dep_iter7 l).mono (hG.lower_tail_sup _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [h_tuple_eq_2]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have subset_k0_k : ∀ x ∈ K0, x ∈ K' := fun x hx => adjoin_membership_transcendence_derivation_height S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => derivation_preserves_adjoin_transcendence_derivation_height S D (fun l => subset_k0_k _ (h l)) hx
  obtain ⟨coeff_lift_surjective, f, hfv, h_obtained_2⟩ := derivation_span_decomposition_transcendence_derivation_height hCK S hch height_bound_6 e σ (fun s => by
      obtain ⟨c, h_alg_map_in_e, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (h_alg_map_in_e t) (hd t l).1
      · rw [h_tuple_eq_2, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [h_tuple_eq_2])
    (fun D => by rw [h_tuple_eq_2]; exact homogeneous_submodule_as_span _ (LinearMap.mem_range_self _ _))
  have h_b_zero : ∀ (t : T') i, b₂ (Sum.inr t) (equiv_fin_map i) = 0 := by
    intro t i
    have := h_delta_pairing (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have derivation_component_mem : ∀ t : T', S.derivation_component (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => h_obtained_2 _ (hpres _ fun l => (hd₂ t l).1) (h_forall_b_y _ (h_b_zero t))
  let vec_2 : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.derivation_component D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [h_tuple_eq_2, map_add, ← h_tuple_eq_2, ← h_tuple_eq_2, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [h_tuple_eq_2, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [h_tuple_eq_2, map_smul, ← h_tuple_eq_2, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', h_submodule_dual_basis, h_delta_prime_bound, lin_indep_bound⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition vec_2
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.derivation_component D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (equiv_fin_map i) = 0 :=
    fun D v boolean_component_weight => (h_threshold D).1 (derivation_factors_through_algebra_map S height_bound_6 hch D v boolean_component_weight)
  have algebra_map_membership : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.derivation_component (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := h_submodule_dual_basis s
    rw [← hD, h_derivation_sum_2 D (hconst D _ hD), h_tuple_eq_2, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_tuple_eq_2]⟩)
  have h_cthickening_subset_2 : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [h_delta_prime_bound]
    split_ifs <;> simp
  have v_le_bound_expr : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v boolean_component_weight => span_decomposition_transcendence_derivation_height f e' σ' (fun j => lin_indep_bound (f j) (hfv j)) boolean_component_weight
  have h_triple_implication : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.derivation_component (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v boolean_component_weight =>
    v_le_bound_expr v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact derivation_component_mem t) boolean_component_weight)
  obtain ⟨-, h_k_exists⟩ := dual_basis_height_bound_transcendence_derivation_height hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.derivation_component (b₂ (Sum.inr t)) P a) (h_t_prime_bound.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' algebra_map_membership h_cthickening_subset_2 h_triple_implication
  have h_trivial_ns : Function.Injective σ' := by
    intro s s' h
    by_contra kernel_nonzero
    have := h_delta_prime_bound s s'
    rw [← h, h_delta_prime_bound s s, if_pos rfl, if_neg kernel_nonzero] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' h_trivial_ns
  let m₃ := G^[3] (G^[2] (G n₂))
  have g_plus_14_le_m3 : g + 14 ≤ m₃ := hG.iterate_growth_bound_growing_function_iteration_bounds 14 g
  let poly_def : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have h_bounded_height_structure : ∀ i c, bounded_height_number_field_structure m₃ (poly_def i c) := by
    intro i c
    have h1 := bounded_height_number_field_structure.finsum_x Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [poly_variable_degree_bound _, height_zero_polynomial_l1_norm_height 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : bounded_height_number_field_structure (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      size_bound_constant _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.sub_2 h1).mono (by omega)
  have h_correction_map : ∀ i c, algebraMap S.E Ω (correction_matrix_entry e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (poly_def i c) := by
    intro i c
    simp [poly_def, correction_matrix_entry, apply_ite, mul_ite]
  have h_correction_in_k0 : ∀ i c, algebraMap S.E Ω (correction_matrix_entry e' σ' i c) ∈ K0 := by
    intro i c
    rw [h_correction_map]
    exact aeval_preserves_intermediate_field_transcendence_derivation_height K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (h_k_exists p.1 p.2).1) (poly_def i c)
  have h_bounded_dep_14 : ∀ i c, bounded_dependence_with_constant (G m₃) y₂ (algebraMap S.E Ω (correction_matrix_entry e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : size_bound_class.number_field_p_adic_transfer G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (correction_matrix_entry e' σ' i c))
      (fun p => (h_k_exists p.1 p.2).2)
      ⟨poly_def i c, 1, h_bounded_height_structure i c, one_is_approximable_at_every_degree _, by simp, by rw [map_one, one_mul, h_correction_map]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, bounded_dependence_with_constant m y (ξ l)) → ∀ j, bounded_dependence_with_constant m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (number_field_setup.algebraic_independence_transfer_transcendence_setup S hS y).mono hm
    · exact hξ l
  have h_last_obtain_3 : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, bounded_rational_expression (G (G^[7] g)) W (equiv_fin_map i) := fun i =>
    (hL.2.2.2.2.1 : size_bound_class.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (equiv_fin_map i)
      ⟨bound_monotone_exponent 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), bound_monotone_exponent 7 (by norm_num) h_last_obtain_3,
        hW _ _ (hgk 7) fun l => (log_height_upper_bound_height_bounds_and_monotonicity l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have card_sum_bound_3 : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have h_extra_43 : ∀ i c, bounded_algebraic_dependence (G (G m₃)) (fun _ : Unit => correction_matrix_entry e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, h_second_component_16, h_coeff_degree_3⟩ := (hL.2.2.1 : size_bound_class.non_indep_bounded_is_small G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (correction_matrix_entry e' σ' i c))
      ⟨card_sum_bound_3, by simp; exact (hgk 15).trans' (by omega), fun _ => h_bounded_dep_14 i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (correction_matrix_entry e' σ' i c))))
    refine ⟨H, hH, h_second_component_16, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← h_coeff_degree_3, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_bounded_expr : ∀ i c, bounded_rational_expression (G (G m₃)) W (algebraMap S.E Ω (correction_matrix_entry e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : size_bound_class.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨card_sum_bound_3, h_last_obtain_3.trans (((by omega : g + 1 ≤ g + 14).trans g_plus_14_le_m3).trans (hG.lower_tail_sup _).le), hW _ _ (hgk 15)
        fun l => (bounded_dep_iter7 l).mono (hG.lift_iterate_monotone (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (h_bounded_dep_14 i c) (h_correction_in_k0 i c)
  have h_bound_le_threshold : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have iterated_growth : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have card_eq_n : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.c_plus_8_le_C (i := 0) ha h_remainder_13
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨number_field_setup.transcendence_data_transcendence_setup.mk a u T' S.ω.g (correction_matrix_entry e' σ') hch height_bound_6 card_eq_n hB' ?_
    (fun l => (bounded_dep_iter7 l).mono h_bound_le_threshold) (fun i => (hquot i).mono h_bound_le_threshold)
    (fun i b => ⟨(h_extra_43 i b).mono iterated_growth, (h_bounded_expr i b).mono iterated_growth⟩) h_threshold ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (h_is_algebraic_2 _).1 c.2
    · intro hx
      exact ⟨⟨x, (h_is_algebraic_2 x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.derivation_component D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.derivation_component (b₂ (Sum.inr t)) P a) := by
        rw [h_derivation_sum_2 D hD, h_tuple_eq_2, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_tuple_eq_2]⟩)
      have h2 : S.derivation_component D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [h_triple_implication _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (span_iff_correction_vanishes e' σ' h_delta_prime_bound Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((span_iff_correction_vanishes e' σ' h_delta_prime_bound Ω (S.derivation_component D P)).1 h)
      choose partition_product_lift hDs using fun s => (h_submodule_dual_basis s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : psi_beta (D - ∑ s, c s • partition_product_lift s) = 0 := by
        have h1 : psi_beta D = ∑ s, c s • psi_beta (partition_product_lift s) := by
          rw [← h_tuple_eq_2 D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← h_tuple_eq_2 (partition_product_lift s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have k_nonneg : S.derivation_component (D - ∑ s, c s • partition_product_lift s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [h_tuple_eq_2, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ k_nonneg i
      rw [Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := span_iff_correction_vanishes e' σ' h_delta_prime_bound S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro boolean_component_weight
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact h_submodule_dual_basis s) : Submodule.span S.E (Set.range e') ≤ vec_2) boolean_component_weight
    · intro boolean_component_weight
      rw [lin_indep_bound v boolean_component_weight]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end valuation_height_bounds_4.derivation_height_main
