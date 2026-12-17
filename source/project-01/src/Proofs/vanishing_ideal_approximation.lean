import Proofs.degenerate_cone_sets
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.vanishing_ideal_approximation
open MvPolynomial Filter special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A
variable {ι : Type} [Fintype ι] {U Z : Set (ι → ℂ)}

def coeffs_in_subring_eventually_holds (Z : Set (ι → ℂ)) : Ideal (place_type_measure_minkowski_constructions ι) := ⨅ x ∈ Z, RingHom.ker (eval x)
omit [Fintype ι] in
theorem mem_vanishing_ideal_iff_vanishing_ideal_approximation_2 {A : place_type_measure_minkowski_constructions ι} : A ∈ coeffs_in_subring_eventually_holds Z ↔ ∀ x ∈ Z, eval x A = 0 := by simp only [coeffs_in_subring_eventually_holds, Ideal.mem_iInf, RingHom.mem_ker]

omit [Fintype ι] in
theorem approximation_implies_eventually_vanishing_ideal_approximation_2 {b : ℕ} (h : algebraic_element b U Z) : ring_like_structure_on_relation U Z := by
  obtain ⟨A, -, e⟩ := h
  exact ⟨Set.range A, e.trans (Set.ext fun x => and_congr_right fun _ => (Set.forall_mem_range (p := fun B => eval x B = 0)).symm)⟩

theorem eventually_approximation_vanishing_ideal_approximation_2 (h : ring_like_structure_on_relation U Z) : ∀ᶠ b in atTop, algebraic_element b U Z := by
  obtain ⟨T, e⟩ := h
  obtain ⟨S, hS⟩ : (Ideal.span T).FG := IsNoetherian.noetherian _
  filter_upwards [eventually_ge_atTop S.card, eventually_ge_atTop (S.sup totalDegree)] with b h1 h2
  refine ⟨fun i => if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩).1 else 0, fun i => ?_, e.trans (Set.ext fun x => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h A hA => ?_⟩)⟩
  · dsimp only
    split_ifs with h
    · exact (Finset.le_sup (f := totalDegree) (S.equivFin.symm ⟨i, h⟩).2).trans h2
    · simp
  · dsimp only
    split_ifs with h'
    · exact (Ideal.span_le (I := RingHom.ker (eval x))).2 h (hS.le (Ideal.subset_span (S.equivFin.symm ⟨i, h'⟩).2))
    · exact map_zero _
  · refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun B hB => ?_) (hS.ge (Ideal.subset_span hA))
    have := h ⟨S.equivFin ⟨B, hB⟩, (S.equivFin ⟨B, hB⟩).2.trans_le h1⟩
    simpa using this

theorem eventually_approximation_and_separation (generic_prime_ideal_filter_property : generic_prime_ideal_condition_arithmetical_definability) (op : ∀ x ∈ U, ∃ g : place_type_measure_minkowski_constructions ι, eval x g ≠ 0 ∧ ∀ y, eval y g ≠ 0 → y ∈ U) (h : is_prime_variety U Z) : ∀ᶠ b in atTop, algebraic_element b U Z ∧ prime_set b Z := by
  refine (eventually_approximation_vanishing_ideal_approximation_2 h.1).and ?_
  obtain ⟨⟨T, e⟩, ⟨x, hx⟩, pr⟩ := h
  obtain ⟨g, g_at_base, hg⟩ := op x (e.le hx).1
  refine generic_prime_ideal_filter_property ι (coeffs_in_subring_eventually_holds Z) Z ⟨fun t => ?_, fun {A B} m => (pr A B (mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.1 m)).imp mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.2 mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.2⟩ (fun y hy A m => mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.1 m y hy)
    (mem_iInf_of_mem g (mem_iInf_of_mem (fun m => g_at_base (mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.1 m x hx)) fun y hy =>
      e.ge ⟨hg y hy.2, fun A hA => hy.1 (mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.2 fun z hz => (e.le hz).2 A hA)⟩))
  exact g_at_base (mem_vanishing_ideal_iff_vanishing_ideal_approximation_2.1 (t.ge (Submodule.mem_top (x := g))) x hx)

theorem G_base_variable (prime_filter_conclusion : prime_filter_property_arithmetical_definability) (generic_prime_ideal_filter_property : generic_prime_ideal_condition_arithmetical_definability) : equivalence_of_conditions := by
  refine fun N M => ⟨fun Y => ⟨fun b h => ⟨⟨approximation_implies_eventually_vanishing_ideal_approximation_2 h.1, prime_filter_conclusion _ b Y h.2.1⟩, h.2.2⟩, fun h => (eventually_approximation_and_separation generic_prime_ideal_filter_property (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun Γ => ⟨fun b h => ⟨⟨approximation_implies_eventually_vanishing_ideal_approximation_2 h.1, prime_filter_conclusion _ b Γ h.2.1⟩, h.2.2⟩, fun h => (eventually_approximation_and_separation generic_prime_ideal_filter_property (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun R h => eventually_approximation_vanishing_ideal_approximation_2 h⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨X i, (eval_X i).trans_ne hi, fun y hy => Function.ne_iff.2 ⟨i, (eval_X i).symm.trans_ne hy⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
    refine ⟨X (.inl i) * X (.inr j), ?_, fun y hy => ?_⟩
    · rw [map_mul, eval_X, eval_X]
      exact mul_ne_zero hi hj
    · rw [map_mul, eval_X, eval_X] at hy
      exact ⟨Function.ne_iff.2 ⟨i, left_ne_zero_of_mul hy⟩, Function.ne_iff.2 ⟨j, right_ne_zero_of_mul hy⟩⟩
end arithmetical_definability.vanishing_ideal_approximation
