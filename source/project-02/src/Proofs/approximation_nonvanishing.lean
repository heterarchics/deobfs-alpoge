import Proofs.valuation_subring_denominator

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing adic_subring_valuation valuation_subring_ideal_avoidance

theorem approx_nonvanish_val.approximation_nonvanishing_valuation {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L] (o : place_type_measure_minkowski_constructions K L)
    (A : Finset (place_type_measure_minkowski_constructions K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : valuation_finsupp_type K L := Finsupp.single o ((genus_2 K L : ℤ) + A.card) - ∑ Q ∈ A, scaled_y0 Q with hD
  have := degree_plus_one_le_val_plus_bound D
  have d : D.degree = genus_2 K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := exists_nonzero_in_divisor_module (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := mem_bounded_iff_valuation_bound.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem locality_implies_field_extension_existence (h : locality_axiom_structure) : def_derivation_height_main_2 := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : lifted_valuation L W, ∃ P Q, center_subring W f (core_K_indexed W Q) = tower_solution.center_subring ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := transcendence_cone_data.ex (k := ResidueField W) (F := V.residue_field_of_lift)
    obtain ⟨P, -⟩ := torsion_point_exponential ht
    exact ⟨P, (h.efficient_chart_covering K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := approx_nonvanish_val.approximation_nonvanishing_valuation (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, range_e_mulvec_iff_fixed, ev⟩, ha⟩ := loc_scale fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : place_type_measure_minkowski_constructions K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, center_subring W f (core_K_indexed W R) = tower_solution.center_subring ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    range_e_mulvec_iff_fixed.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ range_e_mulvec_iff_fixed.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ tower_solution.center_subring ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => range_e_mulvec_iff_fixed.2 (cl b ⟨V, p⟩ s range_e_mulvec_iff_fixed.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 range_e_mulvec_iff_fixed))
  have l := (((valuation_ring_equality_criterion (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).residue_map_eq_zero_iff z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := torsion_point_exponential (transcendental_from_valuation_condition_valuation_derivation_degree (P V) (V.valuation_eq_one_iff_unit_map_nonzero.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (subset_U (hb ⟨V, p⟩).1 (reg p))).2

end bounded_height_framework.filter_structure_shift_lift_convexity
