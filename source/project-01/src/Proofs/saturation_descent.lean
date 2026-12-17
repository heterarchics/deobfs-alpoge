import Proofs.ideal_saturation_main_2
import Proofs.uniform_holding_lifting

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial derivation_frame_existence uniform_lifting_and_separation

theorem uniform_lifting_and_separation.rel_map_commutes (cr : cramer_rule_determinant) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : atom_collection N n a A) (G : Fin c → exponential_map_posdef N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (span_2 ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => extended_jacobian_entry G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => extended_jacobian_entry (span_2 ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem saturation_axioms_implication_chain : saturation_axioms → graded_system_axioms → cramer_rule_determinant → characterization_ideal_saturation_main_theorems → property_finite_descent_ideal_saturation_main_theorems_2 := by
  intro multi_index_sub_add_single gb cr ci N n d a b E J _ _ G₀ ⟨hom, subst_preserves_property, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → exponential_map_posdef N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      is_pull_family (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have rational_theta_series : ∀ (J : Type) [Fintype J] (F : J → exponential_map_posdef N E) f, vanishing_on_common_zero_set F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (multi_index_sub_add_single N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : set_indicator_representation E fun A _ ι => ∀ G : J → exponential_map_posdef N A, span_2 ι G = G₀ → strong_effective_nullstellensatz_c (N - (n + 1)) G ∧ ∃ e γ, exists_good_kahler_form n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (span_2 ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (vanishing_lifting rational_theta_series (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, period_matrix_col0, period_matrix_col1, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨period_matrix_col0, period_matrix_col1⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ is_pull_family (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ subst_preserves_property le can.1).1 can
  obtain ⟨m, t, ht⟩ := uniform_lifting_and_separation.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × exponential_map_posdef N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * det_update_col_def G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := subst_preserves_property k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := uniform_lifting_and_separation.lift fun i => (t i).1.2.2
  have a2 := uniform_lifting_and_separation.lift (Function.uncurry γ₀)
  have a3 := nz rational_theta_series ht
  have a_le_t_minus_invR_times_J_with_Q := set_indicator_representation.all fun i => set_indicator_representation.all fun j => lift_to_QD ((t i).2 j)
  have iterated_double_bound_ackermann_five := nz rational_theta_series (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have iterate_ack_four_le_ack_six := set_indicator_representation.all fun ι : Fin (N - (n + 1)) → J => set_indicator_representation.all fun κ => set_indicator_representation.all fun μ => set_indicator_representation.all fun l => set_indicator_representation.all fun l' => set_indicator_representation.all fun S => set_indicator_representation.all fun S' =>
    vanishing_lifting rational_theta_series (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.holds_for_and (a2.holds_for_and (a3.holds_for_and (a_le_t_minus_invR_times_J_with_Q.holds_for_and (iterated_double_bound_ackermann_five.holds_for_and iterate_ack_four_le_ack_six))))).mono ?_
  rintro A _ ι inj ⟨⟨h, box_power⟩, ⟨γ, box_scalar_multiple⟩, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => box_scalar_multiple (l, S)
  have s : strong_effective_nullstellensatz_c (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := card_le_two_pow_threshold G (fun i => h i * det_update_col_def G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (box_power i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => complex_expression_le_bound i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (box_power i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => poly_struct_invariance ι' κ μ l l' S S' G _ (fun _ => rfl) (uniform_lifting_and_separation.rel_map_commutes cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := bound_le_two_pow_threshold G γ (fun _ => rfl) box_scalar_multiple k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end ideal_saturation_main_theorems
