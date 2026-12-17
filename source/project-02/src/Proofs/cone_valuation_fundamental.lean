import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section Values
variable {K F : Type} [Field K] [Field F] (z : ring_hom_data K F)

private lemma ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ring_hom_data.val, h]

private lemma ring_hom_data.ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]; exact map_one z.φ

private lemma ring_hom_data.valuation_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem hx hy), ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z hx, ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_mul]; rfl

private lemma ring_hom_data.val_respects_aeval {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z (hw i)
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma aeval_mem_subfield_closure {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section approximation_condition_weighted_triple_approximation

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private lemma constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma degree_of_variable {σ : Type} [DecidableEq σ] (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma grow_at_least_succ {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma iterate_le_cone_fundamental_theory {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (iterate_le_cone_fundamental_theory hG k b).trans ((Nat.le_succ _).trans (grow_at_least_succ hG _))

private lemma iterate_monotone_cone_fundamental_theory_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (iterate_le_cone_fundamental_theory hG j b)

end approximation_condition_weighted_triple_approximation

namespace transcendence_cone_data
variable {n : ℕ} (X : transcendence_cone_data n)

private def cone_mk : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma aeval_tau_nonzero {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma height_tau_element {G : ℕ → ℕ} (h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G) (l : Fin n) : bounded_dependence_with_constant (G 1) X.τ (X.τ l) := by
  have h0 : bounded_dependence_with_constant 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, degree_of_variable _, by simp⟩
  exact (h_extra_48 X.cone_mk 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : ring_hom_data X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma cone_val_inv_cone_valuation_height_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G) (hgen : X.good_hypothesis z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : bounded_dependence_with_constant g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : bounded_dependence_with_constant (G g) X.τ x⁻¹ := (h_extra_48 X.cone_mk g x x hx hx).2.2.2.1
  have hxA := hgen x (evaluation_divisibility_monotone (((Nat.le_succ g).trans (grow_at_least_succ hG g)).trans hg) hx)
  have h_compat := hgen _ (evaluation_divisibility_monotone hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← ring_hom_data.valuation_val_mul z hxA h_compat, mul_inv_cancel₀ hx0, ring_hom_data.ring_hom_preserves_one_discriminant_height_main]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma cone_val_aeval_nonzero (hG : good_function_structure_probabilistic_independence_bounds G) (h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G) (hR : has_nat_size.number_field_p_adic_transfer G) (hgen : X.good_hypothesis z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, bounded_dependence_with_constant g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : bounded_height_number_field_structure g p) (kernel_nonzero : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : bounded_rational_expression g w (aeval w p) := ⟨p, 1, hp, constant_one_genericity g, by simp, by simp⟩
  have hx : bounded_dependence_with_constant (G g) X.τ (aeval w p) := (hR X.cone_mk g ι).1 w _ hw hq
  exact (X.cone_val_inv_cone_valuation_height_bounds z hG h_extra_48 hgen hg kernel_nonzero hx).1

end transcendence_cone_data

theorem main_result_cone_prop_implication : cone_lift_preserves_embedding := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, is_match_at⟩ := hL
  obtain ⟨h_extra_48, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (iterate_monotone_cone_fundamental_theory_3 hG hk s).trans (is_match_at s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, bounded_dependence_with_constant s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (evaluation_divisibility_monotone ((Nat.le_succ s).trans ((grow_at_least_succ hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, h_alg_indep_apply, h_second_component_24, h_coeff_degree_3⟩
    have hτ : ∀ l, bounded_dependence_with_constant (G (s + 1)) X.τ (X.τ l) := fun l =>
      evaluation_divisibility_monotone (hG.1 (by omega)) (X.height_tau_element h_extra_48 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (grow_at_least_succ hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (grow_at_least_succ hG _))
    have h_result_8 : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (evaluation_divisibility_monotone ((show G (s + 1) ≤ G (G (G (s + 1))) from iterate_le_cone_fundamental_theory hG 2 _).trans hg) (hτ l))
    apply X.cone_val_aeval_nonzero z hG h_extra_48 hR hgen hg X.τ hτ H (poly_degree_monotone_algebraic_independence_bounding hgs h_second_component_24) (X.aeval_tau_nonzero h_alg_indep_apply)
    rw [(ring_hom_data.val_respects_aeval z X.τ h_result_8 H).2]
    exact h_coeff_degree_3
  · exact fun x hx0 hx => X.cone_val_inv_cone_valuation_height_bounds z hG h_extra_48 hgen h1 hx0 hx
  · intro ι _ w hw
    have h_w_ne_zero : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(ring_hom_data.val_respects_aeval z w h_w_ne_zero p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra kernel_nonzero
      exact X.cone_val_aeval_nonzero z hG h_extra_48 hR hgen h2 w hw p hp kernel_nonzero ((ring_hom_data.val_respects_aeval z w h_w_ne_zero p).2.trans hz)
    · obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ :=
        (hQ X.cone_mk s ι w x ⟨(show Fintype.card X.cone_mk.τ = n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : bounded_rational_expression (G s) w x)
      have hwG : ∀ i, bounded_dependence_with_constant (G s) X.τ (w i) := fun i =>
        evaluation_divisibility_monotone ((Nat.le_succ s).trans (grow_at_least_succ hG s)) (hw i)
      have hbv := X.cone_val_aeval_nonzero z hG h_extra_48 hR hgen h3 w hwG b hb corollary_Q
      obtain ⟨bound_le_t, obtain_witness_2_2⟩ := ring_hom_data.val_respects_aeval z w h_w_ne_zero b
      obtain ⟨-, h_valuation_val⟩ := ring_hom_data.val_respects_aeval z w h_w_ne_zero a
      have complex_sign_to_zmod2 : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← ring_hom_data.valuation_val_mul z bound_le_t (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← h_valuation_val, ← obtain_witness_2_2, eq_div_iff hbv, mul_comm, complex_sign_to_zmod2]
      rw [hxv]
      exact div_mem (aeval_mem_subfield_closure _ a) (aeval_mem_subfield_closure _ b)

end bounded_height_framework.height_bound_conjectures_2.Cone
