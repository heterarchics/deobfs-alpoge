import Proofs.manifold_chart_structure
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace derivative_pairing_integral
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n}

theorem eq_measurable {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.vec_val_eq_is_prop f y = G.vec_val_eq_is_prop g y := by
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin, h.fderiv_eq]

theorem empty_columns_is_zero (y : E n) : G.vec_val_eq_is_prop (fun _ => 0) y = 0 := by
  simp [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin]

variable [FiniteDimensional ℂ V] (C : extended_hypotheses_spectral_sl2_analytic_3) (K : cone_data_transcendence_cone_existence G Z) {c : refined_local_solution_data n Z.M} (sc : smooth_chart_with_positive_determinant c) {A : Set (E n)} (a : A ⊆ c.target)
include C sc a

theorem implies_loc (s s' : K.S) {F g : E n → V} (z : ∀ x ∉ c.source, K.ι s' x = 0) (r : ∀ y ∈ c.target, G.rep (K.ι s') c y = g y) (g_at_base : ∀ y ∉ A, g y = 0)
    (hF : ∀ y ∈ A, G.rep (K.ι s) c y = F y) : K.P.Q s s' = ∫ y, G.q (F y) (g y) := by
  have e1 : ∫ x in c.source, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x m => by rw [z x m, map_zero, zero_div]
  have e2 := ((C.compact_form_uniform_bounds n V G Z).1 _ _ ((K.range _).1 ⟨s, rfl⟩) ((K.range _).1 ⟨s', rfl⟩)).2 K.μ K.atom_2 c sc _ Set.Subset.rfl c.open_source.measurableSet
  have phi_preserves_sum_condition : ∫ y in c.target, G.q (F y) (g y) = ∫ y, G.q (F y) (g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y m => by rw [g_at_base y fun w => m (a w), map_zero]
  rw [c.image_source_eq_target] at e2
  refine ((C.operator_lift_algebra n V G Z K).2.2.2.2.2.2.2.1 s s').trans (e1.symm.trans (e2.trans (Eq.trans (setIntegral_congr_fun c.open_target.measurableSet fun y m => ?_) phi_preserves_sum_condition)))
  change G.q (G.rep (K.ι s) c y) (G.rep (K.ι s') c y) = G.q (F y) (g y)
  by_cases w : y ∈ A
  · rw [r y m, hF y w]
  · rw [r y m, g_at_base y w, map_zero, map_zero]

theorem one_2 (u v : K.S) {f : E n → V} (t : compact_support_smooth A f) (e : K.ι v = G.ext c f) : K.P.Q (K.d u) v = -K.P.Q u (K.d v) := by
  have R := C.D2 n V G Z
  have uniform_exponent_for_power_equality_in_number_fields := (R.2.2.1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c sc
  have flat_energy := (R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 c sc
  obtain ⟨-, x1, C0prime_lower_bound⟩ := R.2.2.2 c A f sc a t
  rw [← e] at x1 C0prime_lower_bound
  obtain ⟨A₁, k, i, l⟩ := exists_compact_between t.1 c.open_target a
  obtain ⟨A', f', t', e'⟩ := (C.symmetric_maps_and_von_mangoldt_structure.2 n V A₁ c.target (G.rep (K.ι u) c) k c.open_target l fun y m => (uniform_exponent_for_power_equality_in_number_fields y m).1.contDiffWithinAt).1
  rw [implies_loc C K sc a (K.d u) v (F := G.vec_val_eq_is_prop f') (g := f) (fun x m => by rw [e]; exact Set.indicator_of_notMem m _) x1 t.2.2 fun y m => by
      rw [K.d_eq, (uniform_exponent_for_power_equality_in_number_fields y (a m)).2]
      exact eq_measurable (mem_of_superset (mem_interior_iff_mem_nhds.1 (i m)) fun z w => (e' z w).symm),
    implies_loc C K sc a u (K.d v) (F := f') (g := G.vec_val_eq_is_prop f) (fun x m => by rw [K.d_eq, C0prime_lower_bound]; exact Set.indicator_of_notMem m _) (fun y m => by
      rw [K.d_eq, (flat_energy y m).2]
      exact eq_measurable (mem_of_superset (c.open_target.mem_nhds m) x1)) (fun y m => (eq_measurable (mem_of_superset (t.1.isClosed.isOpen_compl.mem_nhds m) t.2.2)).trans (empty_columns_is_zero y))
      fun y m => (e' y (interior_subset (i m))).symm]
  exact C.lie_adjugation_intertwining n V G A' A f' f t' t

end derivative_pairing_integral

theorem extended_hypotheses_imply_skew_adjointness : extended_hypotheses_spectral_sl2_analytic_3 → d_antisymmetric := by
  intro C n V _ _ _ G Z K u v
  have R := C.D2 n V G Z
  obtain ⟨m, x, A, χ, P, -⟩ := C.symmetric_maps_and_von_mangoldt_structure.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ) fun x => ⟨Z.c_prime_is_valid x, mem_chart_source _ x, univ_mem⟩
  generalize (fun l => chartAt (E n) (x l)) = c at P
  have sc : ∀ l, smooth_chart_with_positive_determinant (c l) := fun l => ((C.D1 n Z).1 _ (P.c_prime_is_valid l)).1
  have t : ∀ l, compact_support_smooth (A l) fun y => χ l y ^ 2 • G.rep (K.ι v) (c l) y := fun l =>
    (C.symmetric_maps_and_von_mangoldt_structure.2 n V (A l) (c l).target (G.rep (K.ι v) (c l)) (P.test l).1 (c l).open_target (P.sub l) fun y w =>
      ((R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 _ (sc l) y w).1.contDiffWithinAt).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) (fun y => χ l y ^ 2)
        ⟨(P.test l).1, (P.test l).2.1.pow 2, fun y w => by simp only [(P.test l).2.2 y w, zero_pow two_ne_zero]⟩
  choose s hs using fun l => (K.range _).2 (R.2.2.2 (c l) (A l) _ (sc l) (P.sub l) (t l)).1
  have e : v = ∑ l, s l := K.inj (funext fun z => by
    rw [map_sum, Finset.sum_apply, ← one_smul ℝ (K.ι v z), ← P.sum z, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs, clifford_module_structure.ext]
    by_cases w : z ∈ (c l).source
    · rw [Set.indicator_of_mem w, Set.indicator_of_mem w, ContinuousLinearMap.map_smul_of_tower, ← ((R.1 _ z).2 _ (sc l) w).1]
    · rw [Set.indicator_of_notMem w, Set.indicator_of_notMem w, zero_smul])
  have h := fun l => derivative_pairing_integral.one_2 C K (sc l) (P.sub l) u (s l) (t l) (hs l)
  have q : ∀ (a : K.S) (b : Fin m → K.S), K.P.Q a (∑ l, b l) = ∑ l, K.P.Q a (b l) := fun a b => by simp only [operator_data_spectral_sl2_analytic.Q, map_sum, inner_sum]
  clear hs t
  rw [e, map_sum, q, q, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => h l

end ideal_saturation_main_theorems.spectral_sl2_analytic
