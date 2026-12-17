module

public import Proofs.flat_instance_energy
public import Proofs.flat_function_support
import Proofs.schwarz_lemma_log_correction
import Proofs.tree_coloring_potential
import Proofs.exp_sum_monotone_bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)

def flat_second_coordinate_negation_equivalence (F F' : Flat) : Prop :=
  ∀ x : valuation_data_entropy_decomposition_determinant_3 grid_pair, F'.val x = F.val { x with y := fun v => negate_second_coord (x.y v) }

def flat_instance_indexed_norm_entropy_fiber.consistent_coloring (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace flat_instance_indexed_norm_entropy_fiber
variable (F : Flat) {G : ℝ} {a b c : flat_instance_indexed_norm_entropy_fiber}

private theorem E_g_eq_algebraMap {V : Type} [Fintype V] [DecidableEq V] (y : V → grid_pair) : F.g y = eval_subst_valuation y := by
  cases isEmpty_or_nonempty V
  · rw [valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main] <;> simp [Flat.eval_subst_valuation]
  · exact F.flat_mean_sup_projection_equals_g y

theorem ex_nonneg_flat_instance_energy_3 (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem ex_eq_exp_when_nonzero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.int_to_real_add_hom F / G) := by
  simp [ex, h]
theorem ex_eq_zero_when_T_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem ex_monotone_bound (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.int_to_real_add_hom F ≤ b.int_to_real_add_hom F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F G ha]; exact mul_nonneg (ex_nonneg_flat_instance_energy_3 F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [ex_eq_exp_when_nonzero F G ha, ex_eq_exp_when_nonzero F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem ex_monotone_no_shift (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.int_to_real_add_hom F ≤ b.int_to_real_add_hom F) :
    a.ex F G ≤ b.ex F G := by
  simpa using ex_monotone_bound F hG (s := 0) (by simpa using h)

theorem ex_positive (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [ex_eq_exp_when_nonzero F G h]; exact Real.exp_pos _
theorem ex_power_law (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : flat_instance_indexed_norm_entropy_fiber) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F _ ha, ex_eq_zero_when_T_zero F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [ex_eq_exp_when_nonzero F _ ha, ex_eq_exp_when_nonzero F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem up_shifts (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : (a.up c).int_to_real_add_hom F = a.int_to_real_add_hom F + c := by
  exact (add_assoc _ _ _).symm
theorem ex_shift_by_constant (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F G ha, ex_eq_zero_when_T_zero F G (a := a.up c) ha, mul_zero]
  rw [ex_eq_exp_when_nonzero F G ha, ex_eq_exp_when_nonzero F G (a := a.up c) ha, up_shifts, ← Real.exp_add, add_div,
    add_comm]

theorem structure_dominance_transitive_closure.identity_2 (a : flat_instance_indexed_norm_entropy_fiber) : a.structure_dominance_transitive_closure a := Relation.ReflTransGen.refl
theorem structure_dominance_transitive_closure.trans (h : a.structure_dominance_transitive_closure b) (h' : b.structure_dominance_transitive_closure c) : a.structure_dominance_transitive_closure c := Relation.ReflTransGen.trans h h'
theorem matrix_reduction_relation.g_S_bound (h : a.matrix_reduction_relation b) : a.structure_dominance_transitive_closure b := Relation.ReflTransGen.single h

theorem structure_dominance_transitive_closure.of_factorization (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.step_integral z ≤ b.step_integral fun v => r v (z (h v))) : a.structure_dominance_transitive_closure b :=
  (flat_instance_fiber_sigma.matrix_reduction_relation.of_factorization h hy f r hT hw).g_S_bound

private theorem structure_dominance_transitive_closure.both (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.int_to_real_add_hom F ≤ b.int_to_real_add_hom F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨flat_instance_fiber_sigma.matrix_reduction_relation.equiv_nonzero_T hs ih.1, ih.2.trans (flat_instance_fiber_sigma.matrix_reduction_relation.dominates_entropy_le F hs ih.1)⟩

theorem structure_dominance_transitive_closure.dominates_entropy_le (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : a.int_to_real_add_hom F ≤ b.int_to_real_add_hom F := (h.both F h0).2
theorem structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 (h : a.structure_dominance_transitive_closure b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_monotone_no_shift F hG (h.both F)
theorem filtered_ring_structure_witt_verschiebung_filtration.ex_plus_one_le_2n_plus_51 (h : a.filtered_ring_structure_witt_verschiebung_filtration b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_monotone_no_shift F hG fun h0 =>
    ⟨flat_instance_fiber_sigma.filtered_ring_structure_witt_verschiebung_filtration.equiv_nonzero_T h h0, flat_instance_fiber_sigma.filtered_ring_structure_witt_verschiebung_filtration.dominates_entropy_le F h h0⟩

theorem mul_entropy_additive (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).int_to_real_add_hom F = a.int_to_real_add_hom F + b.int_to_real_add_hom F :=
  flat_instance_fiber_sigma.mul_entropy_additive F ha hb
theorem ex_mul_of_mem (a b : flat_instance_indexed_norm_entropy_fiber) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F G ha, zero_mul, ex_eq_zero_when_T_zero]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [ex_eq_zero_when_T_zero F G hb, mul_zero, ex_eq_zero_when_T_zero]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [ex_eq_exp_when_nonzero F G ha, ex_eq_exp_when_nonzero F G hb,
    ex_eq_exp_when_nonzero F G (flat_instance_fiber_sigma.mul_T_nonzero ha hb), mul_entropy_additive F ha hb, add_div, Real.exp_add]

theorem constant_map_entropy_formula {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → grid_pair) : (lift_mul_invariance M y).int_to_real_add_hom F = eval_subst_valuation y * Real.log (Fintype.card M) := by
  classical
  have hT : (lift_mul_invariance M y).T = of_finset_x univ := by
    funext (z : V → M); simp only [lift_mul_invariance, of_finset_x]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (lift_mul_invariance M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, of_finset_x] : (lift_mul_invariance M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [int_to_real_add_hom, show (lift_mul_invariance M y).wt = 0 from rfl, height_function_structure_indexed_norm_entropy_fiber.complexity_zero_weight_eq_val _ h0, hT]
  exact (add_zero _).trans ((F.lift_mul_invariance (A := M) y).trans (by rw [E_g_eq_algebraMap]))

theorem ex_sum_to_prod {ι : Type} [Fintype ι] (a : flat_instance_indexed_norm_entropy_fiber) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : eval_subst_valuation a.y ≤ G) : (a.flat_set_T (∑ i, T i)).ex F G ≤ ∑ i, (a.flat_set_T (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (ex_eq_zero_when_T_zero (a := a.flat_set_T _) F G hs).trans_le (sum_nonneg fun i _ => ex_nonneg_flat_instance_energy_3 F G _)
  have e : ∀ U, U ≠ 0 → (a.flat_set_T U).ex F G =
      Real.exp ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y).sup_valuation_ratio U a.wt / G) * Real.exp (a.w_is_grade_zero / G) := fun U hU => by
    rw [ex_eq_exp_when_nonzero F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (height_function_structure_indexed_norm_entropy_fiber.entropy_exp_sum_inequality _ T a.wt (by simpa [entropy_structure_instance, E_g_eq_algebraMap] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ex_nonneg_flat_instance_energy_3 F G _

open Classical in
theorem fiber_decomposition_ex_bound {M : Type} [Fintype M] (a : flat_instance_indexed_norm_entropy_fiber) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.consistent_coloring S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ eval_subst_valuation fun v : S => a.y v) :
    ∑ m, (a.flat_set_T fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F G ha]
    exact (sum_eq_zero fun m _ => ex_eq_zero_when_T_zero F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [ex_eq_exp_when_nonzero F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => ex_eq_zero_when_T_zero F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => ex_eq_exp_when_nonzero F G m.2).trans_le
    (flat_instance_fiber_sigma.exp_sum_bound_on_flat F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem extend_exponential_upper_bound {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.consistent_coloring S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → grid_pair) (hG : 0 < G) :
    (a.tensor_X_extension v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim (fun v : S => a.y v) q) -
      eval_subst_valuation fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine ex_monotone_bound F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold tensor_X_extension; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, flat_instance_fiber_sigma.entropy_bound_with_log_card_flat_instance_fiber_sigma F a v₀ q c ha S hc h₀⟩

theorem extend_dominates_original {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → grid_pair) : a.structure_dominance_transitive_closure (a.tensor_X_extension v₀ c q) :=
  (flat_instance_fiber_sigma.extended_structure_satisfies_property a v₀ c q).g_S_bound

theorem extend_exponential_lower_bound {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → grid_pair) (hG : 0 < G) :
    a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim a.y q) - eval_subst_valuation a.y) * Real.log (Fintype.card M) / G) ≤
      (a.tensor_X_extension v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [ex_eq_zero_when_T_zero F G ha] using ex_nonneg_flat_instance_energy_3 F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := flat_instance_fiber_sigma.entropy_lower_bound_modified F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← ex_shift_by_constant]
  exact ex_monotone_no_shift F hG fun _ =>
    ⟨flat_instance_fiber_sigma.matrix_reduction_relation.equiv_nonzero_T (flat_instance_fiber_sigma.extended_structure_satisfies_property a v₀ c q) ha, by rw [up_shifts]; exact key⟩

theorem fiber_entropy_le_substitution {M : Type} [Fintype M] (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → flat_instance_indexed_norm_entropy_fiber)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.add_vertex_weight v₀ fun x => (Y (c x)).int_to_real_add_hom F).ex F G ≤ (a.extend_by_choice v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F G (a := a.add_vertex_weight _ _) ha]; exact ex_nonneg_flat_instance_energy_3 F G _
  exact ex_monotone_no_shift F hG fun _ =>
    ⟨flat_instance_fiber_sigma.modified_structure_T_nonzero v₀ c ha hY, flat_instance_fiber_sigma.bound_by_modified F v₀ c ha hY⟩

open Classical in
theorem substitution_exponential_lower_bound {M : Type} [Fintype M] (a : flat_instance_indexed_norm_entropy_fiber) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.consistent_coloring S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → flat_instance_indexed_norm_entropy_fiber) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.extend_by_choice v₀ (c v₀) Y).ex F G ≤ (a.add_vertex_weight v₀ fun x => (Y (c v₀ x)).int_to_real_add_hom F).ex F G *
      Real.exp ((eval_subst_valuation (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        eval_subst_valuation fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F G (a := a.extend_by_choice _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (ex_nonneg_flat_instance_energy_3 F G _) (Real.exp_pos _).le
  have hs := flat_instance_fiber_sigma.commute_flat_instance_fiber_sigma v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).int_to_real_add_hom F
  have h1 := flat_instance_fiber_sigma.matrix_reduction_relation.equiv_nonzero_T (flat_instance_fiber_sigma.extended_structure_satisfies_property a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (ex_monotone_no_shift F hG fun _ => ⟨flat_instance_fiber_sigma.matrix_reduction_relation.equiv_nonzero_T hs h1,
    (flat_instance_fiber_sigma.modified_bound_by F v₀ (c v₀) ha hY).trans (flat_instance_fiber_sigma.matrix_reduction_relation.dominates_entropy_le F hs h1)⟩).trans
    (extend_exponential_upper_bound F (a.add_vertex_weight v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem ex_convex_inequality (a : flat_instance_indexed_norm_entropy_fiber) (y y' : a.V → grid_pair) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.update_fields ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.update_fields y w c).ex F G ^ (1 - θ) * (a.update_fields y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.update_fields y w c).ex F G = 0 from fun _ _ _ => ex_eq_zero_when_T_zero F G ha]
    exact mul_nonneg (Real.rpow_nonneg (ex_nonneg_flat_instance_energy_3 F G _) _) (Real.rpow_nonneg (ex_nonneg_flat_instance_energy_3 F G _) _)
  have boolean_component_weight := (entropy_convex_on_univ F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at boolean_component_weight
  have E : ∀ y w c, (a.update_fields y w c).ex F G = Real.exp (((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio a.T w + c) / G) :=
    fun _ _ _ => ex_eq_exp_when_nonzero F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem integral_scale_linear (hF : F.diophantine_approximation_main_3) (a : flat_instance_indexed_norm_entropy_fiber) {t : ℝ} (ht : 0 ≤ t) : (a.scaling t).int_to_real_add_hom F = t * a.int_to_real_add_hom F := by
  rw [int_to_real_add_hom, int_to_real_add_hom, mul_add, ← entropy_scaling F hF a.y a.wt ht]; rfl
theorem ex_scale_invariant (hF : F.diophantine_approximation_main_3) (a : flat_instance_indexed_norm_entropy_fiber) {t : ℝ} (ht : 0 < t) :
    (a.scaling t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_when_T_zero F _ ha, ex_eq_zero_when_T_zero F _ (a := a.scaling t) ha]
  rw [ex_eq_exp_when_nonzero F _ ha, ex_eq_exp_when_nonzero F _ (a := a.scaling t) ha, integral_scale_linear F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem integral_shift_invariant (a : flat_instance_indexed_norm_entropy_fiber) (h : a.T ≠ 0) (c : grid_pair) : (a.shift c).int_to_real_add_hom F = a.int_to_real_add_hom F := by
  exact congrArg (· + a.w_is_grade_zero) (entropy_shift_invariance F a.y a.wt c)

theorem integral_eq_under_equiv {F F' : Flat} (h : flat_second_coordinate_negation_equivalence F F') (a : flat_instance_indexed_norm_entropy_fiber) : a.int_to_real_add_hom F' = a.swap_parity_below_bound.int_to_real_add_hom F := by
  simp only [int_to_real_add_hom, swap_parity_below_bound, update_fields, height_function_structure_indexed_norm_entropy_fiber.sup_valuation_ratio, entropy_structure_instance, h _]
  rfl
end flat_instance_indexed_norm_entropy_fiber

theorem exists_equiv_flat (F : Flat) (h : F.diophantine_approximation_main_3) : ∃ F' : Flat, F'.diophantine_approximation_main_3 ∧ flat_second_coordinate_negation_equivalence F F' :=
  flat_reflection_exists_indexed_norm_entropy_fiber_3 F h
theorem flat_second_coordinate_negation_equivalence.symm {F F' : Flat} (h : flat_second_coordinate_negation_equivalence F F') : flat_second_coordinate_negation_equivalence F' F := by
  intro x
  have r : ∀ p : grid_pair, negate_second_coord (negate_second_coord p) = p := fun p => by ext i; fin_cases i <;> simp [negate_second_coord]
  rw [h]; cases x; simp [r]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
