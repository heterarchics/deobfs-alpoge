import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
import Proofs.monotone_valuation_filtration
import Proofs.sparse_predicate_algebra
set_option autoImplicit false

namespace parametrization_bound_main_framework.linear_embedding_extension
end parametrization_bound_main_framework.linear_embedding_extension
namespace effective_nullstellensatz_2.linear_embedding_extension
open parametrization_bound_main_framework parametrization_bound_main_framework.linear_embedding_extension
variable [height_bound_class]
open MvPolynomial effective_nullstellensatz_2.M hilbert_function_degree_bounds
open hilbert_function_degree_bounds.C (main_result_6_2 invariant_under_equivalence algebraic_dependence_evaluation place_type_measure_minkowski_constructions)
open hilbert_function_degree_bounds.C.approximation_maps_construction (prime_subgroup rel_iff_char_equiv)
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.tangent_space_structure α τ}

theorem bind1_into_constant_is_eval {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem eval_composed_with_w_is_zero (h : place_type_measure_minkowski_constructions a p) (w : τ → α) : invariant_under_equivalence (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  rel_iff_char_equiv.iff (fun Ω _ c => by rw [bind1_into_constant_is_eval, C_eq_zero]; rfl) (rel_iff_char_equiv.zero (prime_subgroup.bind h fun t => prime_subgroup.par (τ := Empty) (w t)))
theorem eval_composed_with_w_nonzero (h : place_type_measure_minkowski_constructions a p) (w : τ → α) : invariant_under_equivalence (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  rel_iff_char_equiv.iff (fun Ω _ c => by simp only [bind1_into_constant_is_eval, eval_C, exists_const]; rfl) (rel_iff_char_equiv.ne (prime_subgroup.bind h fun t => prime_subgroup.par (τ := Empty) (w t)))
theorem nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem adjugate_times_eval {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz h)⟩
theorem nonunit_iff_has_zero {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.tangent_space_structure α τ) : Prop := ∀ (γ : Type) (ι : α → γ), place_type_measure_minkowski_constructions a fun Ω _ c => p Ω (c ∘ ι)
theorem scaled_y0 [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    invariant_under_equivalence (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := rel_iff_char_equiv.ex (rel_iff_char_equiv.and (eval_composed_with_w_is_zero (h (α ⊕ τ) .inl) .inr) (eval_composed_with_w_nonzero (h' (α ⊕ τ) .inl) .inr))
  rel_iff_char_equiv.mono (by simp only [Fintype.card_empty]; omega) (rel_iff_char_equiv.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem factorization_into_roots [Fintype τ] [Fintype γ] {r : C.tangent_space_structure γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    invariant_under_equivalence (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := rel_iff_char_equiv.ex (rel_iff_char_equiv.and (rel_iff_char_equiv.zero (prime_subgroup.sub (prime_subgroup.mono (a.le_add_left a) (h _ .inl)) (prime_subgroup.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (rel_iff_char_equiv.and (eval_composed_with_w_is_zero (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (eval_composed_with_w_is_zero (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  rel_iff_char_equiv.mono (by simp only [Fintype.card_sum]; omega) (rel_iff_char_equiv.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.tangent_space_structure α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem power_sum_product_bound (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => prime_subgroup.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem G_base_variable (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => prime_subgroup.var t
theorem G_base_constant (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => prime_subgroup.par (ι i)
theorem one_2 : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => prime_subgroup.mono zero_le_one prime_subgroup.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  prime_subgroup.mono (le_trans (by omega) (power_sum_product_bound b j k).1) (prime_subgroup.mul (h b γ ι) (h' b γ ι))
theorem sub_2 (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  prime_subgroup.mono (le_trans (by omega) (power_sum_product_bound b j k).1) (prime_subgroup.sub (prime_subgroup.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (prime_subgroup.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem G_sum {r : Fin a → C.tangent_space_structure α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  prime_subgroup.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (power_sum_product_bound b k 1).1) (prime_subgroup.sum fun i => h i b γ ι)
theorem G_bind {r : τ → C.tangent_space_structure α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => prime_subgroup.mono (power_sum_product_bound b j k).2 (prime_subgroup.bind (h b γ ι) fun t => h' t b γ ι)
theorem G_composition {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : bounded_poly_property N e → α) : G B 1 fun _ _ c => main_result_6_2 (c ∘ i) := fun _ _ ι =>
  prime_subgroup.mono (l.trans (pow_one B).ge) (prime_subgroup.main_result_6_2 (ι ∘ i))
theorem G_succ {p : C.tangent_space_structure α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => polynomial_hom_add_variable (p Ω c) :=
  G_bind (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases one_2 fun t => G_base_variable t)
theorem G_pi {M δ : ℕ} (σ : approx_condition_A M κ δ) (l : M + 1 ≤ B) {p : C.tangent_space_structure (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  G_bind (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (G_base_variable _)) (Fin.cases (G_sum l fun i => mul (G_base_constant (σ.n i)) (G_base_variable i)) fun _ => up (G_base_variable _)))

theorem specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz (ultrafilter_limit_property_via_transfer : elementary_transfer_algebraically_closed) (fr : dense_implies_nonempty_extension) : specialization_transfer_preservation_main := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold approx_condition_A.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    T_inequality_via_sum_indices 2 0 ((Le.le_of_le_R (le_trans (by omega) (iterate_ge_self_approximation_growth_bounds 0 _))).pow (Le.le_of_le_R (le_trans (by omega) (iterate_ge_self_approximation_growth_bounds 0 _))))
  have tr : ∀ {a} {P : algebraic_dependence_evaluation (Fin σ.s)}, invariant_under_equivalence a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    ultrafilter_limit_property_via_transfer _ K F _ β b _ ⟨ty.1, fun R r => have e := tower_le_monotone (j := 8) (l.trans (T_inequality_via_sum_indices (n := 11) 3 2 ((Le.le_of_le_default (a := 20)).mul ((Le.le_of_le_R le_rfl).pow Le.le_of_le_default))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have block_count_with_ceil : g + 65536 ≤ T 2 g := iterate_ge_self_approximation_growth_bounds 2 _
  generalize T 2 g = B at sz tr block_count_with_ceil
  have galois_sum_bound_prop : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have total_scale : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := G_composition sd σ.h
  have A := fun i => G_composition sd (σ.a i)
  have Φ := fun i => G_composition (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (G_succ H) (by decide) galois_sum_bound_prop
  have nd : ∀ {R : C.tangent_space_structure (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (polynomial_hom_add_variable (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (polynomial_hom_add_variable (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (scaled_y0 cf χ (h galois_sum_bound_prop)) le_rfl; this
  have join_adjoin_refinement : Irreducible (polynomial_hom_add_variable (σ.H β)) := by
    have z := mt (tr (rel_iff_char_equiv.zero (χ _ id)) total_scale).1 hy.join_adjoin_refinement.ne_zero
    refine ⟨nonunit_iff_has_zero.2 (((nd (up one_2)).2 ((nonunit_iff_has_zero.1 hy.join_adjoin_refinement.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := (tr (factorization_into_roots cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (G_succ (G_composition sd id)) (by decide) galois_sum_bound_prop)) le_rfl).1 ⟨u, v, e, nonunit_iff_has_zero.1 (not_or.1 n).1, nonunit_iff_has_zero.1 (not_or.1 n).2⟩
    exact (hy.join_adjoin_refinement.isUnit_or_isUnit parameter_y_at_least_one).elim (nonunit_iff_has_zero.2 y2) (nonunit_iff_has_zero.2 h_zero_set_cover)
  have exponent_phase : ∀ {R : C.tangent_space_structure (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (polynomial_hom_add_variable (σ.H β) ∣ R K β ↔ polynomial_hom_add_variable (σ.H b) ∣ R F b) := fun h =>
    (adjugate_times_eval join_adjoin_refinement).trans ((not_congr (nd h)).trans (adjugate_times_eval hy.join_adjoin_refinement).symm)
  have membership_predicate_from_set_family : ∀ {R : C.tangent_space_structure (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.divisibility_condition_construction_data β (R K β) ↔ σ.divisibility_condition_construction_data b (R F b)) := fun h =>
    exponent_phase (up (G_bind h fun i => G_succ (A i)))
  have π := fun i => G_pi σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (eval_composed_with_w_is_zero (τ := Empty) (prime_subgroup.sub (prime_subgroup.par (σ.h σ.μ)) (prime_subgroup.mono zero_le_one prime_subgroup.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans block_count_with_ceil)) (Z.trans total_scale))
  have coeff_bounded_by_X_pow : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    prime_subgroup.mono (by rw [pow_one]; omega) (prime_subgroup.pow _ (prime_subgroup.var i))
  exact ⟨o, join_adjoin_refinement, mt (membership_predicate_from_set_family (up (G_base_variable _))).1 hy.del, fun j => (exponent_phase (up (sub_2 (G_succ (A _)) (mul (G_succ (A _)) (G_base_variable _))))).2 (hy.main_result_3_2 j),
    (membership_predicate_from_set_family (up (G_bind (G_pi σ (by omega) H) Φ))).2 hy.on, fun i => (membership_predicate_from_set_family (up (G_bind (sub_2 (mul (π i) (G_base_variable _)) (mul (π _) (G_base_variable i))) Φ))).2 (hy.eq i),
    mt (membership_predicate_from_set_family (up (G_bind (mul (G_base_variable _) (π _)) Φ))).1 hy.off, fun i => (membership_predicate_from_set_family (up (sub_2 (coeff_bounded_by_X_pow i) (G_sum (by omega) fun l =>
      mul (G_composition (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.integral_dependence_property_proof i)⟩

end effective_nullstellensatz_2.linear_embedding_extension
