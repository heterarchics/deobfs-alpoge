import Proofs.algebraic_independence_closure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
theorem range_subset_algebraic_closure (dom : filter_map_eval_ratio) [IsAlgClosed Ω] {f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {j n : ℕ} {a : Fin N → Ω} (h : density_condition_good_points_density f j n a) :
    range a ⊆ epsilon_closure (range (orbit_action f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact mem_closure_iff_algebraic.2 (h.iterate_system.2 ▸ dom N _ Ω a h.iterate_system.1 l)
theorem range_subset_sum_elim {ξ η index_map_x η' : Fin N → Ω} (a : range ξ ⊆ epsilon_closure (range index_map_x)) (b : range η ⊆ epsilon_closure (range η')) :
    range (Sum.elim ξ η) ⊆ epsilon_closure (range (Sum.elim index_map_x η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (val_mono_of_divides subset_union_left)) (b.trans (val_mono_of_divides subset_union_right))
theorem algebraic_element_in_field (fix : unique_fixed_point_nearby) [IsAlgClosed Ω] (F : IntermediateField dual_algebraic_closure_Q Ω) {g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → witt_ideal dual_algebraic_closure_Q (Sum.elim x y') = witt_ideal dual_algebraic_closure_Q (Sum.elim x y) → H_det_one g y' ≠ H_det_one g y) (m1 : ∀ l, x l ∈ F)
    (rho_inv_mul_eq_one : ∀ l, H_det_one g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[dual_algebraic_closure_Q] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars dual_algebraic_closure_Q).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (rho_inv_mul_eq_one s)))
    · rw [← transcendence_degree_comap_rename φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [H_det_one, den, ← eval_as_cons, aeval_composition_aeval_homogeneous_representation, map_div₀]
  exact hu ▸ u.2
theorem main_degree_bound_existence_algebraic_independence_heights_3 (deg : cocycle_vanishing) (dom : filter_map_eval_ratio) (fix : unique_fixed_point_nearby) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (f f' : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → density_condition_good_points_density f j a ξ →
    density_condition_good_points_density f' j a η → Top S (Sum.elim (orbit_action f j ξ a) (orbit_action f' j η a)) → N < rank_in_subset dual_algebraic_closure_Q (Sum.elim (orbit_action f j ξ a) (orbit_action f' j η a)) →
    T ^ c < (iterate_system f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ orbit_action f' j η i ∧
      witt_ideal dual_algebraic_closure_Q (Sum.elim (orbit_action f j ξ i) η') = witt_ideal dual_algebraic_closure_Q (Sum.elim (orbit_action f j ξ i) (orbit_action f' j η i)) ∧
      H_det_one (f' (j + i)) η' = H_det_one (f' (j + i)) (orbit_action f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have max_valuation : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin dual_algebraic_closure_Q (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have h_adjoin_membership : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin dual_algebraic_closure_Q (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, orbit_action f' j η i l ∈ IntermediateField.adjoin dual_algebraic_closure_Q (range ξ ∪ range (orbit_action f' j η (i + 1))) := by
    exact fun i hi l => algebraic_element_in_field fix _ (H i hi) (coefficient_mem_intermediate_field h_adjoin_membership f j i) max_valuation (IntermediateField.isAlgebraic_adjoin_iff.2
      (mem_closure_iff_algebraic.1 (val_mono_of_divides subset_union_right (mem_closure_iff_algebraic.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin dual_algebraic_closure_Q (range ξ ∪ range (orbit_action f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => max_valuation
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 h_adjoin_membership)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (orbit_action f j ξ a) η (IntermediateField.adjoin dual_algebraic_closure_Q (range ξ)) h d o'.iterate_system.1 (o'.iterate_system.2 ▸ t)
    (coefficient_mem_intermediate_field (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => mem_closure_iff_algebraic.1 (closure_monotone_via_subset (range_subset_algebraic_closure dom o) (adjoin_subset_integral_closure hx))) ?_ ?_)
  · rw [o'.iterate_system.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.iterate_system.2]
    by_contra! k
    refine r.not_ge ((degree_monotone_in_range (z' := orbit_action f j ξ a) ?_).trans (by simpa using degree_le_card_index (orbit_action f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (subset_alg_indep_closure _) (range_subset_iff.2 fun l => mem_closure_iff_algebraic.2 (k l))
def rel (g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) dual_algebraic_closure_Q :=
  rename (Sum.inl ∘ Sum.inr) (polynomial_hom_add_variable g l.succ) * rename Sum.inr (polynomial_hom_add_variable g 0) -
    rename (Sum.inl ∘ Sum.inr) (polynomial_hom_add_variable g 0) * rename Sum.inr (polynomial_hom_add_variable g l.succ)
theorem kernel_orthogonality_iff {g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ H_det_one g (z ∘ Sum.inl ∘ Sum.inr) = H_det_one g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, eval_as_cons, funext_iff, H_det_one, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem den_nondegenerate_under_complexity_decrease {ι Ω' : Type} [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : witt_ideal dual_algebraic_closure_Q z' ≤ witt_ideal dual_algebraic_closure_Q z)
    (e : Fin N → ι) {g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← eval_as_cons, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem complexity_monotone_under_composition {ι κ Ω' : Type} [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : witt_ideal dual_algebraic_closure_Q z' ≤ witt_ideal dual_algebraic_closure_Q z)
    (e : κ → ι) : witt_ideal dual_algebraic_closure_Q (z' ∘ e) ≤ witt_ideal dual_algebraic_closure_Q (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem equal_ratios_implies_range_inclusion (dom : filter_map_eval_ratio) [IsAlgClosed Ω] {g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : H_det_one g (z ∘ Sum.inl ∘ Sum.inr) = H_det_one g (z ∘ Sum.inr)) : range z ⊆ epsilon_closure (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact subset_alg_indep_closure _ ⟨i, rfl⟩
  · exact closure_monotone_via_subset (range_subset_iff.2 fun s => adjoin_subset_integral_closure (e ▸ coefficient_mem_intermediate_field (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (mem_closure_iff_algebraic.2 (dom N g Ω _ b l))
theorem main_perturbation_existence (int : polynomial_transfer_property) (dom : filter_map_eval_ratio) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type)
    [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : lie_adjoint_and_bilinear_forms N), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η') = witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) → H_det_one g η' = H_det_one g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : lie_adjoint_and_bilinear_forms N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ H_det_one g b = H_det_one g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := den_nondegenerate_under_complexity_decrease i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (polynomial_hom_add_variable g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, eval_as_cons, den]
  have poly_f := (kernel_orthogonality_iff (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, real_inequality_convexity⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (rename_mul_degree_bound (bind_first_poly_degree_bound _ _) (bind_first_poly_degree_bound _ _) _ _)
          (rename_mul_degree_bound (bind_first_poly_degree_bound _ _) (bind_first_poly_degree_bound _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), poly_f s], fun Ω' _ _ _ z o k =>
      (degree_monotone_in_range (equal_ratios_implies_range_inclusion dom (den_nondegenerate_under_complexity_decrease k Sum.inr y') ((kernel_orthogonality_iff (den_nondegenerate_under_complexity_decrease k (Sum.inl ∘ Sum.inr) y) (den_nondegenerate_under_complexity_decrease k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (complexity_monotone_under_composition k Sum.inl)).trans (degree_monotone_in_range ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (subset_alg_indep_closure _))))⟩
    (equal_ratios_implies_range_inclusion dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (bind_first_poly_degree_bound g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k fourier_transform_sum_b_identity => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := exists_valuation_reduction j
  obtain ⟨term_one_x, total_scale⟩ := real_inequality_convexity O r P m (by rwa [← e'] at k)
  have power_p_minus_one_in_closure := P.witt_ideal term_one_x
  have a_prime_decomposition : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at total_scale power_p_minus_one_in_closure
  have four_vector_interleave := (ev dual_algebraic_closure_Q a b (r ∘ η')).symm.trans_ne total_scale
  have convexity_bound_2 := right_ne_zero_of_mul (left_ne_zero_of_mul four_vector_interleave)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul four_vector_interleave (by rw [k, sub_self]), i ▸ a_prime_decomposition ▸ P.height_monotone_under_map_reduction_ring_height_bounds (fun s => m (.inl s)) fun s => term_one_x (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul four_vector_interleave), convexity_bound_2, (kernel_orthogonality_iff (z := Sum.elim (Sum.elim a b) (r ∘ η')) fourier_transform_sum_b_identity convexity_bound_2).1 fun s => power_p_minus_one_in_closure (poly_f s)⟩

end height_chain_conjectures.K
