import Proofs.bounded_monic_evaluation
import Proofs.bounded_complex_properties_2
import Proofs.rank_bound_monotonicity
import Proofs.generic_point_filter
import Proofs.valuation_subring_galois_descent

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.growth_degree_bounds_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix MvPolynomial tower_exp_and_integral_bounds
attribute [local irreducible] nat_poly_bound_growth_bound_predicates
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [derivation_basis_structure ℂ γ] {a a' : α}
def shift_le_x (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (derivation_basis_structure.ι ℂ α),
  V.valuation (i.elim 1 (derivation_basis_structure.e a)) ≤ V.valuation (j.elim 1 (derivation_basis_structure.e a)) ↔ V'.valuation (i.elim 1 (derivation_basis_structure.e a')) ≤ V'.valuation (j.elim 1 (derivation_basis_structure.e a'))
def domain_conditions (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem shift_le_x.approx_const (h : shift_le_x V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → derivation_basis_structure.ι ℂ α) : domain_conditions χ V (derivation_basis_structure.e a ∘ k) ↔ domain_conditions χ V' (derivation_basis_structure.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem transpose_2 (b : growth_param_conditions R) (c : to_lex_ordering ℂ α ≤ R) {G : α → Prop} (g : complex_invariance R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', shift_le_x V a V' a' → Φ V a → Φ V' a') (h : holds_for_all_large_primes_def fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := bound_A_monotone 1 R
  have b' : 65536 ≤ R := b
  refine K.holds_free_lattice_evaluation.v_invariant_under_proj _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (bound_A_monotone 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.holds_free_lattice_evaluation.field_base_ranking_condition Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv valuation_subring_relation (A 1 R) w' a' w a := equiv_preserves_second_component (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (derivation_basis_structure.ι ℂ α), analytic_path_structure (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, fast_growing_bounds_algebraic.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (derivation_basis_structure.e a) := by
      rintro (_ | i)
      exacts [⟨constant_polynomial_valuation (alpha_k_is_integer (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [fast_growing_bounds_algebraic.ev]⟩, ⟨variable_satisfies (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [valuation_subring_relation, base_scale_factor, fast_growing_bounds_algebraic.ev, sub_eq_zero] using e _ _ (mv_poly_height_bound_mono (arithmetical_definability.mv_poly_height_bound_sub p q (by omega)) (iterated_map_bound_bounded_k b)) (constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := cell_lifting_data.T.valuation_subring_from_prime_ideal_valuation_galois_descent (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem boundedness_monotone_in_radius {b : β} (h : triangular_group_structure ℂ R a b) (l : R ≤ R') : triangular_group_structure ℂ R' a b := fun j => (h j).imp fun _ h => ⟨mv_poly_height_bound_mono h.1 l, h.2⟩
theorem relation_pair_intro {b : β} {c : γ} (h : triangular_group_structure ℂ R b c) : triangular_group_structure ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, fast_growing_bounds_algebraic.ev ((a, b), t) (rename (Sum.map .inr id) P) = fast_growing_bounds_algebraic.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, rank_preserved_under_injective_rename (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem cardinality_of_function_space [Fintype κ] : to_lex_ordering ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem dimension_product_bound [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : to_lex_ordering ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (cardinality_of_function_space.trans_le p) (cardinality_of_function_space.trans_le q))).trans
    (le_trans (by omega) ((arithmetical_definability.a_le_t_minus_invR_times_J le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem algebraic_closedness_monotone {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {f : T.R} {x : T.X}
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (arithmetical_definability.eqv_monotone e l)⟩
theorem property_monotone_in_R_weight_approximation_proportionality_4 (h : bounded_moment_condition m R f) (l : R ≤ R') : bounded_moment_condition m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨mv_poly_height_bound_mono k.1 l, k.2⟩, h.2.2.2⟩
theorem membership_char_equivalence : m.triplet_structure V x ↔ domain_conditions m.χ V (variable_radius_two m x) := by
  simp only [domain_conditions, map_one, main_structure_graded_algebra_evaluation_complex.triplet_structure, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem alg_hom_preserves_ideal_membership {m₁ : T₁.main_structure_graded_algebra_evaluation_complex} (φ : T.R →ₐ[algebraic_closure_Q_in_C] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.infl_bound_via_A (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.integral_closure_top_le_B bot_le (m₁.coeq_mem_span h)) a
  m₁.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.mem_B_iff_mem_Galois_and_integral.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.mem_B_iff_mem_Galois_and_integral.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem threshold_count (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem evaluation_equivariance (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g, threshold_count]
theorem box_sum_over_finite_set (m : T.main_structure_graded_algebra_evaluation_complex) (f : T.R) (x : T.X) : {b | ∃ y, variable_radius_two m y = variable_radius_two m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.exists_nonindep_polynomial f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : fast_growing_structure F)
include g
theorem bound_A_by_F (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (tower_index_monotone h x).trans (g.le x)
theorem of_lb_and (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ iterate_99 F R := Function.monotone_iterate_of_id_le (bound_A_by_F g 0) h R
theorem to_onnf_abbrev (product_at_index_definition : evaluation_range_property F) (h : galois_analytic_division_framework m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, bounded_moment_condition m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', shift_le_x V a V' a' → Φ V a → Φ V' a')
    (a : holds_for_all_large_primes_def fun _ V => ∀ x, Φ V (variable_radius_two m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (variable_radius_two m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => algebraic_closedness_monotone (transpose_2 (le_trans h.1 (bound_A_by_F g 0 R)) ((dimension_product_bound h.2.1 c).trans (bound_A_by_F g 1 R)) (product_at_index_definition T m R h ι u c s) φ
    (galois_descent_valuation.generic_point_transfer a fun _ _ k => Set.forall_mem_range.2 k)) (bound_A_by_F g 2 _) p b d V e _ ⟨x, rfl⟩
theorem property_C_monotone (product_at_index_definition : evaluation_range_property F) : twist_bound_statement (iterate_99 F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact algebraic_closedness_monotone (to_onnf_abbrev g product_at_index_definition (monotone_in_ring_extension h (bound_A_by_F g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (bound_A_by_F g 1 R))) (by rintro (_ | i); exacts [property_monotone_in_R_weight_approximation_proportionality_4 a (bound_A_by_F g 0 R), property_monotone_in_R_weight_approximation_proportionality_4 (b i) (bound_A_by_F g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (of_lb_and g 3)
theorem M_of (group_span_via_action : almost_complex_lattice_automorphic.valuation_frobenius_approximation.step_2_commutator_property) (en : main_conclusion_algebraic_characterization F) (product_at_index_definition : evaluation_range_property F) : M.step_2_commutator_property (iterate_99 F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.triplet_structure V (t • L.l y)) ↔ domain_conditions m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [galois_descent_valuation.eval_lam_scalar_eq L u]; exact membership_char_equivalence.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.degree_eq_e.1.ne' ((m.degree_eq_e.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.integer_matrix_one i)).2 y, o] using w i k
    simp only [galois_descent_valuation.eval_lam_scalar_eq L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, membership_char_equivalence.2 v⟩
  refine ⟨fun j f => alg_hom_preserves_ideal_membership _ fun i => algebraic_closedness_monotone ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (of_lb_and g 0) p a b V c, fun y k => ?_⟩
  exact (algebraic_closedness_monotone (to_onnf_abbrev g product_at_index_definition (monotone_in_ring_extension h (bound_A_by_F g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((arithmetical_definability.group_element_mul ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((iterated_map_bound_bounded_k (k := 1) h.1).trans (bound_A_by_F g 1 R))))
    (fun i => property_monotone_in_R_weight_approximation_proportionality_4 (l.2 i.1 i.2) (bound_A_by_F g 0 R)) (fun V w => domain_conditions m₁.χ V w.1 → ∃ j, domain_conditions m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.approx_const _ fun i => .inl (i, ())).2 v)).imp fun j => (k.approx_const _ fun i => .inr ((j, i), ())).1)
    (galois_descent_valuation.generic_point_transfer (group_span_via_action T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (membership_char_equivalence.2 u)).imp fun j => (e V y j).1)) (of_lb_and g 3) p a b V c y
      (membership_char_equivalence.1 k)).imp fun j => (e V y j).2
end fast_growing_bounds_algebraic.M.growth_degree_bounds_2
