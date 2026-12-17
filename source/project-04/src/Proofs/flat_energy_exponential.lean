module

public import Proofs.flat_instance_energy_weight
public import Proofs.flat_valuation_support
import Proofs.height_log_correction
import Proofs.fiber_expansion_decomp
import Proofs.exp_sum_monotone_bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)

def flat_equivalence (F F' : Flat) : Prop := ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, F'.val x = F.val { x with y := fun v => negate_second_coord (x.y v) }

def flat_instance_indexed_norm_entropy_fiber.consistent_coloring (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace flat_instance_indexed_norm_entropy_fiber
variable (F : Flat) {G : ℝ} {a b c : flat_instance_indexed_norm_entropy_fiber}

theorem ex_nonneg_flat_instance_energy_2 (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem ex_formula_nonzero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.flat_energy F / G) := ite_eq_right h
theorem ex_formula_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem ex_bound (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.flat_energy F ≤ b.flat_energy F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (ex_formula_zero F G h0).trans_le (mul_nonneg (ex_nonneg_flat_instance_energy_2 F G b) (Real.exp_pos _).le)
  · rw [ex_formula_nonzero F G h0, ex_formula_nonzero F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem ex_monotone_in_weight (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.flat_energy F ≤ b.flat_energy F) : a.ex F G ≤ b.ex F G := by
  simpa using ex_bound F hG (s := 0) (by simpa using h)

theorem ex_positive (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (ex_formula_nonzero F G h).symm
theorem ex_scale_G (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : flat_instance_indexed_norm_entropy_fiber) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [ex_formula_zero F G h0, ex_formula_zero F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [ex_formula_nonzero F G h0, ex_formula_nonzero F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem weight_shift_by_up (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : (a.up c).flat_energy F = a.flat_energy F + c := (add_assoc ..).symm
theorem ex_shift_by_up (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [ex_formula_zero F G h0, ex_formula_zero F G (a := a.up c) h0, mul_zero]
  · rw [ex_formula_nonzero F G h0, ex_formula_nonzero F G (a := a.up c) h0, weight_shift_by_up, add_div, Real.exp_add, mul_comm]

theorem structure_dominance_transitive_closure.Le_refl (a : flat_instance_indexed_norm_entropy_fiber) : a.structure_dominance_transitive_closure a := Relation.ReflTransGen.refl
theorem structure_dominance_transitive_closure.trans (h : a.structure_dominance_transitive_closure b) (h' : b.structure_dominance_transitive_closure c) : a.structure_dominance_transitive_closure c := Relation.ReflTransGen.trans h h'
theorem field_lifting_and_implicit_function.mapped_sub (h : a.field_lifting_and_implicit_function b) : a.structure_dominance_transitive_closure b := Relation.ReflTransGen.single h

theorem structure_dominance_transitive_closure.entailment_intro (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.step_integral z ≤ b.step_integral fun v => r v (z (h v))) : a.structure_dominance_transitive_closure b :=
  field_lifting_and_implicit_function.mapped_sub (flat_instance_fiber_sigma.field_lifting_and_implicit_function.entailment_intro h hy f r hT hw)
theorem structure_dominance_transitive_closure.counting_at_N_bound (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : a.flat_energy F ≤ b.flat_energy F := flat_instance_fiber_sigma.structure_dominance_transitive_closure.counting_at_N_bound F h h0
theorem structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 (h : a.structure_dominance_transitive_closure b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_monotone_in_weight F hG fun h0 => ⟨flat_instance_fiber_sigma.structure_dominance_transitive_closure.ne_zero_of_equiv h h0, flat_instance_fiber_sigma.structure_dominance_transitive_closure.counting_at_N_bound F h h0⟩
theorem filtered_ring_structure_witt_verschiebung_filtration.ex_upper_bound_probabilistic_independence_bounds_2 (h : a.filtered_ring_structure_witt_verschiebung_filtration b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_monotone_in_weight F hG fun h0 => ⟨flat_instance_fiber_sigma.filtered_ring_structure_witt_verschiebung_filtration.ne_zero_of_equiv h h0, flat_instance_fiber_sigma.filtered_ring_structure_witt_verschiebung_filtration.counting_at_N_bound F h h0⟩

theorem weight_mul_additive (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).flat_energy F = a.flat_energy F + b.flat_energy F := flat_instance_fiber_sigma.weight_mul_additive F ha hb
theorem ex_mul_multiplicative_flat_instance_energy (a b : flat_instance_indexed_norm_entropy_fiber) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_formula_zero F G ha, zero_mul]
    exact ex_formula_zero F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [ex_formula_zero F G hb, mul_zero]
    exact ex_formula_zero F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [ex_formula_nonzero F G ha, ex_formula_nonzero F G hb, ex_formula_nonzero F G (flat_instance_fiber_sigma.mul_T_ne_zero ha hb), weight_mul_additive F ha hb, add_div,
    Real.exp_add]

theorem weight_of_constant_assignment {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → euclidean_plane) :
    (mem_and_inv_mem_implies_reduction_nonzero M y).flat_energy F = eval_subst_valuation y * Real.log (Fintype.card M) := by
  classical
  have hT : (mem_and_inv_mem_implies_reduction_nonzero M y).T = constant_on_finset_indicator (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← flat_instance_fiber_sigma.f_g_eq F, ← F.mem_and_inv_mem_implies_reduction_nonzero, ← entropy_val_simp, ← valuation_structure_indexed_norm_entropy_fiber.entropy_zero_weight_equals_val _ (basis_element_nonzero_entropy_decomposition_determinant _)]
  exact (add_zero _).trans (congrArg (fun T => (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio (X := fun _ => M) T 0) hT)

theorem ex_recurrence_sum {ι : Type} [Fintype ι] (a : flat_instance_indexed_norm_entropy_fiber) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : eval_subst_valuation a.y ≤ G) :
    (a.flat_set_T (∑ i, T i)).ex F G ≤ ∑ i, (a.flat_set_T (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (ex_formula_zero F G (a := a.flat_set_T _) h0).trans_le (sum_nonneg fun _ _ => ex_nonneg_flat_instance_energy_2 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 a.y).exp_height_sum_le_sum_exp_height T a.wt ((flat_instance_fiber_sigma.f_g_eq F a.y).trans_le h) hG h0) (Real.exp_pos (a.kronecker_delta_index / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (ex_formula_nonzero F G (a := a.flat_set_T _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (ex_formula_nonzero F G (a := a.flat_set_T _) hi).symm
  · exact (ex_formula_zero F G (a := a.flat_set_T _) (not_not.1 hi)).symm

open Classical in
theorem fiber_entropy_bound {M : Type} [Fintype M] (a : flat_instance_indexed_norm_entropy_fiber) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.consistent_coloring S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ eval_subst_valuation fun v : S => a.y v) :
    ∑ m, (a.flat_set_T fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => ex_formula_zero F G (funext fun x => ?_)).trans_le (ex_nonneg_flat_instance_energy_2 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [ex_formula_nonzero F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => ex_formula_zero F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => ex_formula_nonzero F G m.2).trans_le
    (flat_instance_fiber_sigma.flat_exp_sum_bound_from_injective_map F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem fiber_entropy_upper_bound {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.consistent_coloring S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → euclidean_plane) (hG : 0 < G) :
    (a.flat_glue_vertex v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((eval_subst_valuation (Sum.elim (fun v : S => a.y v) q) - eval_subst_valuation fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  ex_bound F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, flat_instance_fiber_sigma.energy_univ_upper_bound F a v₀ q c h0 S hc h₀⟩

theorem fiber_extension_preserves_property {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → euclidean_plane) : a.structure_dominance_transitive_closure (a.flat_glue_vertex v₀ c q) := field_lifting_and_implicit_function.mapped_sub (flat_instance_fiber_sigma.construction_flat_instance_fiber_sigma a v₀ c q)

theorem fiber_entropy_lower_bound {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : flat_instance_indexed_norm_entropy_fiber) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → euclidean_plane) (hG : 0 < G) :
    a.ex F G * Real.exp ((eval_subst_valuation (Sum.elim a.y q) - eval_subst_valuation a.y) * Real.log (Fintype.card M) / G) ≤
      (a.flat_glue_vertex v₀ c q).ex F G := by
  rw [mul_comm, ← ex_shift_by_up]
  refine ex_monotone_in_weight F hG fun h0 => ⟨flat_instance_fiber_sigma.field_lifting_and_implicit_function.ne_zero_of_equiv (flat_instance_fiber_sigma.construction_flat_instance_fiber_sigma ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (weight_shift_by_up ..).trans_le (flat_instance_fiber_sigma.base_energy_lower_bound F a v₀ q c' ρ h0 hT hw hc)

theorem substitution_entropy_upper_bound {M : Type} [Fintype M] (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → flat_instance_indexed_norm_entropy_fiber)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F).ex F G ≤ (a.extend_by_choice v₀ c Y).ex F G :=
  ex_monotone_in_weight F hG fun h0 => ⟨flat_instance_fiber_sigma.norm_nonzero v₀ c h0 hY, flat_instance_fiber_sigma.norm_composed_le_norm F v₀ c h0 hY⟩

open Classical in
theorem substitution_entropy_lower_bound {M : Type} [Fintype M] (a : flat_instance_indexed_norm_entropy_fiber) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.consistent_coloring S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → flat_instance_indexed_norm_entropy_fiber) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.extend_by_choice v₀ (c v₀) Y).ex F G ≤ (a.add_vertex_weight v₀ fun x => (Y (c v₀ x)).flat_energy F).ex F G *
      Real.exp ((eval_subst_valuation (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - eval_subst_valuation fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (fiber_entropy_upper_bound F (a.add_vertex_weight v₀ fun x => (Y (c v₀ x)).flat_energy F) S c hc h₀ _ hG)
  refine le_trans (ex_monotone_in_weight F hG fun h => ?_) ((flat_instance_fiber_sigma.eval_composition_identity_flat_instance_fiber_sigma v₀ (c v₀) _ _).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := flat_instance_fiber_sigma.field_lifting_and_implicit_function.ne_zero_of_equiv (flat_instance_fiber_sigma.construction_flat_instance_fiber_sigma a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, flat_instance_fiber_sigma.norm_le_norm_restriction F v₀ (c v₀) h0 hY⟩

theorem entropy_convexity_inequality (a : flat_instance_indexed_norm_entropy_fiber) (y y' : a.V → euclidean_plane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.flat_set_fields ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.flat_set_fields y w c).ex F G ^ (1 - θ) * (a.flat_set_fields y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (ex_nonneg_flat_instance_energy_2 ..) _) (Real.rpow_nonneg (ex_nonneg_flat_instance_energy_2 ..) _))
  have h := (entropy_convex_on_univ F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.flat_set_fields y w c).ex F G = Real.exp (((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem scaling_entropy_homogeneity (hF : F.diophantine_approximation_main_3) (a : flat_instance_indexed_norm_entropy_fiber) {t : ℝ} (ht : 0 ≤ t) : (a.loc_scale t).flat_energy F = t * a.flat_energy F :=
  (congrArg (· + t * a.kronecker_delta_index) (entropy_scaling F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem scaling_entropy_invariance (hF : F.diophantine_approximation_main_3) (a : flat_instance_indexed_norm_entropy_fiber) {t : ℝ} (ht : 0 < t) : (a.loc_scale t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [ex_formula_zero F G h0, ex_formula_zero F _ (a := a.loc_scale t) h0]
  · rw [ex_formula_nonzero F G h0, ex_formula_nonzero F _ (a := a.loc_scale t) h0, scaling_entropy_homogeneity F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem shift_entropy_invariance (a : flat_instance_indexed_norm_entropy_fiber) (h : a.T ≠ 0) (c : euclidean_plane) : (a.shift c).flat_energy F = a.flat_energy F :=
  have _ := h
  congrArg (· + a.kronecker_delta_index) (entropy_shift_invariance F a.y a.wt c)

theorem equivalent_flat_entropy_equality {F F' : Flat} (h : flat_equivalence F F') (a : flat_instance_indexed_norm_entropy_fiber) : a.flat_energy F' = a.rmk_dual.flat_energy F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (mk_valuation_data_entropy_decomposition_determinant R a.y) = F.val (mk_valuation_data_entropy_decomposition_determinant R fun v => negate_second_coord (a.y v)) := h _
  change _ = (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 fun v => negate_second_coord (a.y v)).sup_valuation_ratio a.T a.wt + a.kronecker_delta_index
  simp only [flat_energy, valuation_structure_indexed_norm_entropy_fiber.sup_valuation_ratio, entropy_val_simp, h1]
end flat_instance_indexed_norm_entropy_fiber

theorem flat_existence_of_equivalent (F : Flat) (h : F.diophantine_approximation_main_3) : ∃ F' : Flat, F'.diophantine_approximation_main_3 ∧ flat_equivalence F F' := flat_reflection_exists_indexed_norm_entropy_fiber_2 F h
theorem flat_equivalence.symm {F F' : Flat} (h : flat_equivalence F F') : flat_equivalence F' F := fun x => by
  have h2 (p : euclidean_plane) : negate_second_coord (negate_second_coord p) = p := by
    ext i
    fin_cases i <;> simp [negate_second_coord]
  simp only [h _, h2]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
