import Proofs.parametrization_bound_framework
import Proofs.aeval_rename_evaluation
import Proofs.ball_containment_valuation

set_option autoImplicit false
namespace parametrization_bound_main_framework.structured_decomposition_partition
open MvPolynomial reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds hilbert_function_degree_bounds.C.approximation_maps_construction bounded_height_framework_2.V.primcodable_structure NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem tower_monotonicity_hilbert_irreducibility_nullstellensatz {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := T_monotone_in_both_args (tower_le_monotone h) e le_rfl
theorem bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : has_small_degree_annihilator g t) (l : g ≤ g') : has_small_degree_annihilator g' t :=
  h.imp fun _ u => ⟨u.1, monotone_in_degree_ball_containment_valuation_properties l u.2.1, u.2.2⟩
theorem relation_monotone_in_degree_hilbert_irreducibility_nullstellensatz {g' : ℕ} (h : B.smooth_nonvanishing_theta_structure g y w) (l : g ≤ g') : B.smooth_nonvanishing_theta_structure g' y w := ⟨h.1, h.2.1.trans l, fun i => bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz (h.2.2 i) l⟩
theorem ratio_of_evaluations_is_algebraic (al : master_axioms) (h : B.smooth_nonvanishing_theta_structure g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : bounded_height_number_field_conditions g n)
    (b : bounded_height_number_field_conditions g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    constructed_bound ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := linear_map_preserves_reduction w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 main_composite_result_height_bounds primrec2_pair_fst
theorem determinant_good_degree_bound {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, bounded_height_number_field_conditions g (n l)) (b : ∀ l, bounded_height_number_field_conditions g (m l)) (s : card σ ≤ g) :
    bounded_height_number_field_conditions (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (bound_card_product_function_space o (fun μ => X (c μ)) n m) :=
  valuation_sub_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (a o) (monotone_in_degree_ball_containment_valuation_properties (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (valuation_finsum_finprod fun μ =>
    valuation_mul_ball_containment_valuation_properties (X_degree_one _) (monotone_in_degree_ball_containment_valuation_properties (Nat.mul_le_mul_right _ s) (valuation_finsum_finprod fun l => valuation_mul_ball_containment_valuation_properties (monotone_in_degree_ball_containment_valuation_properties (Nat.mul_le_mul_right _ (μ l).is_le) (valuation_pow_ball_containment_valuation_properties (a l) _))
      (monotone_in_degree_ball_containment_valuation_properties (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (valuation_pow_ball_containment_valuation_properties (b l) _))).2)).1)) (valuation_mul_ball_containment_valuation_properties (b o) (monotone_in_degree_ball_containment_valuation_properties
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (valuation_finsum_finprod fun l => valuation_pow_ball_containment_valuation_properties (b l) d).2))

theorem hilbert_irreducibility_with_valuation_bound (al : master_axioms) (main_bounded_result : zero_set_volume_bound) (sp : subgroup_bound_via_pairing) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.smooth_nonvanishing_theta_structure g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (matrix_divisibility_implies_subspace_preservation : ∀ c, card (Z c) ≤ g) (box_power : ∀ a, bounded_height_number_field_conditions g (F a))
    (box_scalar_multiple : ∀ c l, bounded_height_number_field_conditions g (n c l) ∧ bounded_height_number_field_conditions g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), good_intermediate_field (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), zero_preserving_map w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, zero_preserving_map w x → ¬has_small_degree_annihilator (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.le_of_le_R (shifted_iterate_le_self k g)
  choose Q field_extension_valuation_closure existence_of_t_and_pi using fun c => main_bounded_result ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (matrix_divisibility_implies_subspace_preservation c)).trans
    (T_inequality_via_sum_indices 1 0 ((a0 0 0).add (a0 0 0))), fun l => ratio_of_evaluations_is_algebraic al h g1 lam (box_scalar_multiple c l).1 (box_scalar_multiple c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.le_of_le_R (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl)
  generalize T 30 (T 8 g) = d at field_extension_valuation_closure d1
  choose t ht using fun c => rational_poly_as_monomial_sum (field_extension_valuation_closure c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.le_of_le_default).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, bounded_height_number_field_conditions g P → bounded_height_number_field_conditions g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => valuation_rename_ball_containment_valuation_properties b _, fun _ _ x mu P => aeval_rename_sum_map_hilbert_irreducibility_nullstellensatz x mu _ _ P⟩
  obtain ⟨K, var_index_eq, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, bounded_height_number_field_conditions (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * log2_color_count (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      T_inequality_via_sum_indices 7 39 (((a0 _ _).add ((Le.add Le.le_of_le_default ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.le_of_le_default)
    refine ⟨fun c => bound_card_product_function_space (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => monotone_in_degree_ball_containment_valuation_properties s
      (determinant_good_degree_bound (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (box_scalar_multiple c l).1) (fun l => hr.1 _ (box_scalar_multiple c l).2) (matrix_divisibility_implies_subspace_preservation c)),
      fun Ω _ x mu c z => ?_⟩
    have := ring_hom_eval_eq_one_iff (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, ev_X_inr] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (relation_monotone_in_degree_hilbert_irreducibility_nullstellensatz h (shifted_iterate_le_self _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (matrix_divisibility_implies_subspace_preservation c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (T_inequality_via_sum_indices 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [monotone_in_degree_ball_containment_valuation_properties (shifted_iterate_le_self _ _) (hr.1 _ (box_power none)), monotone_in_degree_ball_containment_valuation_properties (shifted_iterate_le_self _ _) (hr.1 _ (box_power (some a))), var_index_eq c]) (by
      rintro (_ | a | c) <;> simp only [ev_eq_z, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := existence_of_t_and_pi c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [ev_eq_z, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains.trans l', fun i => hypotheses_implication_chain _⟩,
    by positivity, T_inequality_via_sum_indices 1 107 ((Le.le_of_le_R (T_inequality_via_sum_indices 3 39 d2)).mul (Le.le_of_le_R (main_theorem_chain_3_main_implication_chains.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => rel_inf_le p (fun μ => (hypotheses_implication_chain _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (matrix_divisibility_implies_subspace_preservation c)),
    fun p b => finite_place_integral_bound_hilbert_irreducibility_nullstellensatz p (fun μ => (hypotheses_implication_chain _).1) b this _⟩

end
end parametrization_bound_main_framework.structured_decomposition_partition
