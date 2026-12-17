import Proofs.measurable_closure_axioms
set_option autoImplicit false

noncomputable section
open arithmetical_definability.construction_data_bounded_families_cusp_forms
namespace derivation_frame_existence.primcodable_structure
namespace quadratic_form_integral_limit
def tail_2 (n d N : ℕ) (t : ℕ → ℂ) (i : extended_index_type_sieve_bilinear_intersection_axioms n d N) : ℂ := t (has_injective_code.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → multivariate_ideal_membership (tail_2 n d N t) → polynomial_approximation_property_computable_height_bounds_4 (E b) b (degree_bounded_polynomial (tail_2 n d N t)) (tail_2 n d N t)
theorem primrec_composition_preserves_relation {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : prime_ideal_with_homogeneous_conditions Γ k) : prime_ideal_with_homogeneous_conditions Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem predicate_pullback_morphism (K : full_closure_structure) (m : uniform_bound_properties) (reduction_map_nonvanishing_coefficient : rational_function_closure) (d_dx2 : multivariate_polynomial_closure) {E : ℕ → ℕ} (hE : Primrec E) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {n d N b : Γ.α → ℕ} (hn : prime_ideal_with_homogeneous_conditions Γ n) (hd : prime_ideal_with_homogeneous_conditions Γ d) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hb : prime_ideal_with_homogeneous_conditions Γ b) :
    formula_in_context Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a)).2.2.2.1
  have v := K.morphism_encodability_closure.2.2.1 (Γ.index_reindexing_map fun a => extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a)) (fun z => has_injective_code.cd z.2) i
  obtain ⟨t, p, u⟩ := reduction_map_nonvanishing_coefficient Γ n d N (fun a => tail_2 (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := d_dx2 Γ (fun a => extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => tail_2 (n a) (d a) (N a) (Γ.arr a)) _ (primrec_composition_preserves_relation hE hb) hb hn v p
  have l := K.measurable_instance.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (primrec_composition_preserves_relation (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end quadratic_form_integral_limit
open quadratic_form_integral_limit in
theorem main_implication_chain_transfer : godel_class_exists → full_closure_structure → bounded_minimization_computable_godel_encoding_and_encodability → uniform_bound_properties → rational_function_closure → multivariate_polynomial_closure → distance_completeness → computable_fin_encoding := by
  rintro ⟨L⟩ K s m reduction_map_nonvanishing_coefficient d_dx2 co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrec_snd_unpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : prime_ideal_with_homogeneous_conditions (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := predicate_pullback_morphism K m reduction_map_nonvanishing_coefficient d_dx2 hE _ (primrec_composition_preserves_relation u1 k) (primrec_composition_preserves_relation u1 (primrec_composition_preserves_relation primrec_snd_unpair k)) (primrec_composition_preserves_relation primrec_snd_unpair (primrec_composition_preserves_relation primrec_snd_unpair k)) (K.mor ((top L).index_reindexing_map fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).index_reindexing_map fun _ => ℕ) (fun _ => Unit) (K.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d sum_type_cardinality_bound N H1_pi_plus_terms_le_exp_T y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend has_injective_code.cd y 0) (pm l1 (pm sum_type_cardinality_bound H1_pi_plus_terms_le_exp_T))
  simp only [Nat.unpair_pair] at q
  rw [Q, show tail_2 n d N (Function.extend has_injective_code.cd y 0) = y from funext fun i => has_injective_code.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end derivation_frame_existence.primcodable_structure
