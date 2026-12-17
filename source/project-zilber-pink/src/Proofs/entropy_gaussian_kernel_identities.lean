module

public import Proofs.shifted_convolution_exponent
public import Proofs.delta_function_encoding

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
open Flat (eval_subst_valuation)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem entropy_bound_exp {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → grid_pair) (hG : 0 < G) {v : ℝ} (boolean_component_weight : eval_subst_valuation y ≤ v) :
    (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold flat_instance_indexed_norm_entropy_fiber.ex
  split_ifs
  · positivity
  · rw [flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem shift_invariant_ex (a : flat_instance_indexed_norm_entropy_fiber) (c : grid_pair) : (a.shift c).ex F G = a.ex F G := by
  unfold flat_instance_indexed_norm_entropy_fiber.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [flat_instance_indexed_norm_entropy_fiber.integral_shift_invariant F a h c]

theorem T_decomposition_sum (t u : weighted_family A) (z : ∀ v, (pair_height_add s t u).X v) :
    (pair_height_add s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [pair_height_add, opaque_ext_implies_bound, flat_instance_indexed_norm_entropy_fiber.up, ite_mul, sum_ite_eq]

theorem formula_delta_kernel_encoding {t u : weighted_family A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (pair_height_add s t u).X v) :
    (pair_height_add s t u).step_integral z = t.w_is_grade_zero + u.w_is_grade_zero - s * Real.log (Fintype.card A) := by
  rw [flat_instance_indexed_norm_entropy_fiber.step_integral, sum_eq_zero fun v _ => ?_]
  · simp only [pair_height_add, opaque_ext_implies_bound, flat_instance_indexed_norm_entropy_fiber.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def fiber_weight_sum (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : weighted_family M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  w_is_grade_zero := c

theorem identity_delta_kernel_encoding (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    delta_function_structure (fiber_weight_sum M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem shifted_gaussian_partition_identity {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (pair_height_add s (fiber_weight_sum M q c) (fiber_weight_sum M q' c')).structure_dominance_transitive_closure
      ((flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M (pair_height_add s (fiber_weight_sum M q c) (fiber_weight_sum M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := identity_delta_kernel_encoding M q c
    have D' := identity_delta_kernel_encoding M q' c'
    rw [T_decomposition_sum]
    simp only [flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, prod_const_one, one_mul]
    split_ifs with hz
    · set omega_ne_zero_x : M := z (.inl none)
      rw [sum_eq_single omega_ne_zero_x, show (fun l => z (.inl l)) = fun _ => omega_ne_zero_x from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => omega_ne_zero_x from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [formula_delta_kernel_encoding (t := fiber_weight_sum M q c) (u := fiber_weight_sum M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance]
    exact le_rfl

private theorem point_in_segment_convex_combination {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : grid_pair) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem gaussian_kernel_exponential_bound {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (pair_height_add s (fiber_weight_sum M q (-(γ / 2 * Real.log (Fintype.card M))))
        (fiber_weight_sum M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : eval_subst_valuation (pair_height_add s (fiber_weight_sum M q (-(γ / 2 * Real.log (Fintype.card M))))
      (fiber_weight_sum M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → grid_pair := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (convex_hull_monotone_indexed_norm_entropy_fiber_3 _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (point_in_segment_convex_combination ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (point_in_segment_convex_combination (hq p) s) using 1;
        convert hS 0 1 (point_in_segment_convex_combination ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (point_in_segment_convex_combination (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [pair_height_add, opaque_ext_implies_bound, fiber_weight_sum, flat_instance_indexed_norm_entropy_fiber.up]
    · rw [hP, perimeter_trapezoid_formula hα hγ hs.le]
      have h1 := (sqrt_upper_lower_bounds (x := 0 - 0) hs).2
      have h2 := (sqrt_upper_lower_bounds (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (shifted_gaussian_partition_identity q q' _ _) hG).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant]
  refine (mul_le_mul_of_nonneg_left (entropy_bound_exp F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def constant_kernel_construction (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → grid_pair) (c : ℝ) : weighted_family Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  w_is_grade_zero := c

private theorem perimeter_bound_by_pi_times_radius {V : Type} [Fintype V] (y : V → grid_pair) (c : grid_pair) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : eval_subst_valuation (fun v => y v + c) ≤ Real.pi * R := by
  rw [translation_invariant_indexed_norm_entropy_fiber]
  refine (approx_bound_indexed_norm_entropy_fiber y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [constant_zero_indexed_norm_entropy_fiber, zero_add]

theorem bounded_weight_component_norm {M Q : Type} [Fintype M] [Fintype Q] {q : Q → grid_pair} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(constant_kernel_construction M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [constant_kernel_construction] using hR
  · exact hq p

theorem gaussian_kernel_self_pair_bound {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → grid_pair} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (pair_height_add s (constant_kernel_construction M q c) (constant_kernel_construction M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := bounded_weight_component_norm (M := M) hR hq c
  have h1 : eval_subst_valuation (fun l => (constant_kernel_construction M q c).d l + !₂[0, s]) ≤ Real.pi * R := perimeter_bound_by_pi_times_radius _ _ hR hd
  have h2 : eval_subst_valuation (constant_kernel_construction M q c).d ≤ Real.pi * R := by simpa using perimeter_bound_by_pi_times_radius _ 0 hR hd
  have h_zero_locus_prop : (pair_height_add s (constant_kernel_construction M q c) (constant_kernel_construction M q c)).structure_dominance_transitive_closure
      (((flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M fun l => (constant_kernel_construction M q c).d l + !₂[0, s]).mul (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M (constant_kernel_construction M q c).d)).up
        (2 * c)) := by
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [T_decomposition_sum, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [formula_delta_kernel_encoding (t := constant_kernel_construction M q c) (u := constant_kernel_construction M q c) (fun _ _ => rfl) (fun _ _ => rfl), flat_instance_indexed_norm_entropy_fiber.step_integral,
        sum_eq_zero fun v _ => ?_]
      · simp [constant_kernel_construction, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance] <;> linarith
      · rcases v <;> rfl
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F h_zero_locus_prop hG).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_mul_of_mem]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (entropy_bound_exp F M _ hG h1) (entropy_bound_exp F M _ hG h2)
    (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem gaussian_kernel_equivariance (e : B ≃ A) (t u : weighted_family A) :
    (pair_height_add s (t.preimage_2 e) (u.preimage_2 e)).ex F G = (pair_height_add s t u).ex F G := by
  rw [← matrix_form_unit_reduction F s G (t.preimage_2 e) (u.preimage_2 e), ← matrix_form_unit_reduction F s G t u]
  exact matrix_form_equiv_invariance F e s G (fun _ => t) (fun _ => u) 1

private theorem dependent_product_surjection {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, weighted_family (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, delta_function_structure (e i) (ψ i)) :
    (weighted_family.iInf_mem_x e).structure_dominance_transitive_closure (((e 0).mul (weighted_family.iInf_mem_x fun i : Fin q => e i.succ)).preimage_2
      (Fin.consEquiv M).symm) := by
  refine relation_from_weight_and_data (delta_function_structure.iInf_mem_x h) ((delta_function_structure.mul (h 0) (delta_function_structure.iInf_mem_x fun i => h i.succ)).preimage_2 _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem gaussian_kernel_product_submultiplicative (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, weighted_family (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, delta_function_structure (t i) (ψ i)) (hu : ∀ i, delta_function_structure (u i) (ψ' i)) :
    (pair_height_add s (weighted_family.iInf_mem_x t) (weighted_family.iInf_mem_x u)).ex F G ≤ ∏ i, (pair_height_add s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, weighted_family (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, delta_function_structure (e i) (φ i)) → (weighted_family.iInf_mem_x e).structure_dominance_transitive_closure (weighted_family.pair_bounded _) := fun h =>
      relation_from_weight_and_data (delta_function_structure.iInf_mem_x h) (delta_function_structure.pair_bounded _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [weighted_family.iInf_mem_x, weighted_family.pair_bounded])
    rw [Fin.prod_univ_zero]
    exact (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (bilinear_form_congr (hp ht) (hp hu)) hG).trans (bilinear_form_trivial_expectation F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (bilinear_form_congr (dependent_product_surjection ht) (dependent_product_surjection hu)) hG).trans ?_
    rw [gaussian_kernel_equivariance F (Fin.consEquiv M).symm, ex_mul_multiplicativity F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
