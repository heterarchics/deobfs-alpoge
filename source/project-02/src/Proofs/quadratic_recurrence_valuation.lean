import Proofs.derivation_subring_properties

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Polynomial WithZero
open scoped Classical LaurentSeries

namespace quadratic_recurrence_valuation
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem algebra_map_preserves_quadratic_recurrence {A : Type} [CommRing A] [Algebra K A] (J : L →ₐ[K] A) {n : ℕ} {u : L} {c : Fin n → K}
    {q : Fin n → Fin n → Fin n → K} {w : Fin n → L} (h : theta_system u c q w) : theta_system (J u) c q fun i => J (w i) :=
  fun i => by simpa only [map_add, map_mul, map_sum, map_smul, AlgHom.commutes] using congrArg J (h i)

theorem beta_sum_bound {u : L} {G : Finset L} (c : L → K[X]) :
    ∑ g ∈ G, aeval u (c g) * g ∈ gen (⊤ : Subring K) ((insert u G : Finset L) : Set L) := by
  refine Subring.sum_mem _ fun g hg => Subring.mul_mem _ ?_ (mem_gen_of_mem_set (by simp [hg]))
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebra_map_mem_gen trivial) (Subring.pow_mem _ (mem_gen_of_mem_set (by simp)) _)

theorem valuation_relation_existence [IsAlgClosed K] [transcendence_cone_data K L] {x : place_type_measure_minkowski_constructions K L} {u z : L} (hu : x.to_fin_conversion u = 1) (hz : x.1 z ≤ 1) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), z ∈ Set.range w ∧ (∀ i, x.1 (w i) ≤ 1) ∧
      theta_system u (fun i => x.ev (w i)) q w := by
  have u0 : u ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at hu
  have matrix_of_pair_index : x.1 u = exp (-1) := by rw [x.v_factors_through_W u0, hu]
  have u1 : x.1 u ≤ 1 := ((x.valuation_of_over_prime_positive u0).1 (by omega)).le
  obtain ⟨G, hG⟩ := finite_generation_of_valuation_ideals (unit_implies_transcendental x hu) (valuation_one_implies_separable x hu)
  obtain ⟨g1, g2⟩ := hG x u1
  refine (shifted_inclusion_derivation.build_covering_data (x := x) (R := ⊤) (O := x.1.integer) u0
    (fun y hy => ⟨hy, trivial⟩) (fun y hy => ?_) (insert u G) (gen_le_iff.2 ⟨fun a _ => valuation_unit_bound_valuation_derivation_degree x a, fun y hy => ?_⟩)
    (fun y hy => ?_) {z} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz)).imp
      fun n ⟨w, q, a, b, _, c⟩ => ⟨w, q, a (by simp), b, c⟩
  · have e : x.1 (evaluation_residual x y) < 1 := x.valuation_sub_algebra_map_lt_one hy
    change x.1 (evaluation_residual x y / u) ≤ 1
    rcases eq_or_ne (evaluation_residual x y) 0 with e0 | e0
    · simp [e0]
    · have := (x.valuation_of_over_prime_positive e0).2 e
      rw [map_div₀, matrix_of_pair_index, x.v_factors_through_W e0, ← exp_sub, ← exp_zero, exp_le_exp]
      omega
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [u1, g1 y hy]
  · obtain ⟨c, c', a, b⟩ := g2 y hy
    refine ⟨_, beta_sum_bound c', fun e => by simp [e] at a, ?_, ?_⟩
    · change x.1 _ ≤ 1
      rw [map_inv₀, a, inv_one]
    · rw [mul_comm, b]; exact beta_sum_bound c

end quadratic_recurrence_valuation

theorem level7_implies_finitely_generated_coefficients (h : level_7_prop) : valuation_approximation_hierarchy.norm_axiomatization_property := by
  intro K L _ _ _ _ _ _ x u J left_kernel_of_one_minus_eps z
  obtain ⟨e1, e2⟩ := h.has_laurent_expansion K L x u
  have hu := e1.2 ⟨J, left_kernel_of_one_minus_eps⟩
  have e := e2 J left_kernel_of_one_minus_eps
  have hz : x.1 (z * u ^ log (x.1 z)) ≤ exp 0 := ((e _).1 0).2 fun l hl => by
    rw [← sub_add_cancel l (log (x.1 z)), (e z).2.2]
    exact ((e z).1 (log (x.1 z))).1 (le_exp_of_log_le le_rfl) _ (by omega)
  obtain ⟨n, w, q, ⟨i, hi⟩, b, c⟩ := quadratic_recurrence_valuation.valuation_relation_existence hu hz
  have c' := quadratic_recurrence_valuation.algebra_map_preserves_quadratic_recurrence J c
  rw [left_kernel_of_one_minus_eps.1] at c'
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset K, (∀ i, x.ev (w i) ∈ s) ∧ ∀ i a a', q i a a' ∈ s :=
    ⟨Finset.univ.image (fun i => x.ev (w i)) ∪ Finset.univ.image fun p : Fin n × Fin n × Fin n => q p.1 p.2.1 p.2.2,
      fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
      fun i a a' => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, a, a'), Finset.mem_univ _, rfl⟩)⟩
  have m := (h.hahn_series_bound K n 1 1 _ q _ one_pos c' fun i l hl => ((e (w i)).1 0).1 (b i) l (by omega)).1
    (Subfield.closure (s : Set K)).toSubring (by simp)
    (fun i => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s1 i))
    (fun i a a' => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s2 i a a')) i
  refine ⟨s, fun l => ?_⟩
  rw [← (e z).2.2 (log (x.1 z)), ← hi]
  rcases eq_or_ne (l + log (x.1 z)) 0 with relative_measure_of_cell_submodule | relative_measure_of_cell_submodule
  · have := (e (w i)).2.1 0 (b i)
    rw [neg_zero, zpow_zero, mul_one] at this
    rw [relative_measure_of_cell_submodule, this]
    exact Subfield.subset_closure (s1 i)
  · exact m _ relative_measure_of_cell_submodule

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
