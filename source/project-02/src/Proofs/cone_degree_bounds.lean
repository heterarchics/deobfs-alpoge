import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone.cone_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {n : ℕ}

private abbrev cone_mk (X : transcendence_cone_data n) : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P := (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  have := (bounded_poly_closure_properties_holds σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem degree_of_variable {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem zero_polynomial_satisfies_property {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem valuation_mul_ball_containment_transcendence {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (hR : bounded_height_number_field_structure g' R) : bounded_height_number_field_structure (g + g') (P * R) :=
  (bounded_poly_closure_properties_holds σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem height_pow_number_field_approximation_and_witt_vectors {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (k : ℕ) :
    bounded_height_number_field_structure (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem monomial_genericity {σ : Type} (i : σ) (k : ℕ) : bounded_height_number_field_structure k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using height_pow_number_field_approximation_and_witt_vectors (degree_of_variable i) k

private theorem cone_aeval {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, bounded_height_number_field_structure g' (f i)) : bounded_height_number_field_structure (g + g * g') (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem evaluation_divisibility_monotone {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hB, hz⟩

private theorem degree_bound_aeval_2 {G : ℕ → ℕ} (h_size_param : has_nat_size.entropy_admissibility G) {X : transcendence_cone_data n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, bounded_dependence_with_constant g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_dependence_with_constant (G g) X.τ (aeval w P) :=
  (h_size_param.2.1 (cone_mk X) g ι).1 w (aeval w P) hw ⟨P, 1, hP, constant_one_genericity g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem cone_inv_membership {G : ℕ → ℕ} (h_size_param : has_nat_size.entropy_admissibility G) {X : transcendence_cone_data n} {g : ℕ} {a : X.K}
    (ha : bounded_dependence_with_constant g X.τ a) : bounded_dependence_with_constant (G g) X.τ a⁻¹ :=
  (h_size_param.1 (cone_mk X) g a a ha ha).2.2.2.1

private theorem system_pow_as_aeval (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem cone_system_pow_height_bound {G : ℕ → ℕ} (h_size_param : has_nat_size.entropy_admissibility G) {Q : System} {X : transcendence_cone_data n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, bounded_dependence_with_constant s X.τ (x p)) (p : Fin Q.N) :
    bounded_dependence_with_constant (G s) X.τ (Q.pow x p) := by
  rw [system_pow_as_aeval]
  refine degree_bound_aeval_2 h_size_param x hx ?_
  split_ifs
  · exact poly_degree_monotone_algebraic_independence_bounding ((Nat.div_le_self _ _).trans hW) (monomial_genericity p _)
  · exact zero_polynomial_satisfies_property s

theorem cone_pow_times_power_height_bound {G : ℕ → ℕ} (h_size_param : has_nat_size.entropy_admissibility G) {Q : System} {X : transcendence_cone_data n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, bounded_dependence_with_constant s X.τ (x p))
    (ha : bounded_dependence_with_constant s X.τ a) (p : Fin Q.N) (e : ℕ) :
    bounded_dependence_with_constant (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, bounded_dependence_with_constant (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact evaluation_divisibility_monotone (by omega) ha
    · exact evaluation_divisibility_monotone (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine degree_bound_aeval_2 h_size_param w hw (poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (g := Q.W) ?_ (monomial_genericity none e)))
  · omega
  · split_ifs
    · exact poly_degree_monotone_algebraic_independence_bounding (Nat.div_le_self _ _) (monomial_genericity _ _)
    · exact zero_polynomial_satisfies_property _

private theorem system_weight_bounded_by_W {Q : System} (hL : Q.entropy_admissibility) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def cone_sign_split_monomial (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem cone_sign_split_eval_identity (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (cone_sign_split_monomial Q p) = Q.loc_scale a⁻¹ z p := by
  unfold cone_sign_split_monomial System.loc_scale
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem cone_sign_split_monomial_height_bound {Q : System} (hL : Q.entropy_admissibility) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    bounded_height_number_field_structure (1 + s) (cone_sign_split_monomial Q p) := by
  have hp := system_weight_bounded_by_W hL p
  unfold cone_sign_split_monomial
  refine valuation_mul_ball_containment_transcendence (degree_of_variable _) ?_
  split_ifs
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (monomial_genericity _ _)
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (monomial_genericity _ _)

theorem cone_four_iterate_height_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_size_param : has_nat_size.entropy_admissibility G) {Q : System} {X : transcendence_cone_data n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.entropy_admissibility) (hQ : Q.has_nat_size s) (hz : ∀ p, bounded_dependence_with_constant s X.τ (z p))
    (ha : bounded_dependence_with_constant s X.τ a) :
    (∀ p, bounded_dependence_with_constant (G^[4] s) X.τ (Q.loc_scale a⁻¹ z p)) ∧
      ∀ S l, bounded_dependence_with_constant (G^[4] s) X.τ (aeval (Q.loc_scale a⁻¹ z) (Q.δ S l))⁻¹ := by
  have homogeneous_component_id : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := homogeneous_component_id s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, bounded_dependence_with_constant (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact evaluation_divisibility_monotone (by omega) (hz q)
    · exact cone_inv_membership h_size_param ha
    · exact evaluation_divisibility_monotone (by omega) ha
  have bound_monotone_exponent : ∀ b, b ≤ G b := fun b => by have := homogeneous_component_id b; omega
  have im_lower_bound_relaxation : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact bound_monotone_exponent _
  have h_sq_le_pow4 : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ im_lower_bound_relaxation; rw [Function.iterate_succ_apply' G 2]; exact bound_monotone_exponent _
  have homogeneous_scaling_identity : ∀ p, bounded_dependence_with_constant (G^[2] s) X.τ (Q.loc_scale a⁻¹ z p) := fun p => by
    rw [← cone_sign_split_eval_identity]
    exact degree_bound_aeval_2 h_size_param w hw (poly_degree_monotone_algebraic_independence_bounding (by omega) (cone_sign_split_monomial_height_bound hL hW p))
  refine ⟨fun p => evaluation_divisibility_monotone h_sq_le_pow4 (homogeneous_scaling_identity p), fun S l => ?_⟩
  have hB : bounded_height_number_field_structure (s + s * (1 + s)) (aeval (cone_sign_split_monomial Q) (Q.δ S l)) :=
    cone_aeval ((hQ.2 l).2 S).2 _ (cone_sign_split_monomial_height_bound hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have complex_sign_to_zmod2 : aeval (Q.loc_scale a⁻¹ z) (Q.δ S l) = aeval w (aeval (cone_sign_split_monomial Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (cone_sign_split_monomial Q i)) = Q.loc_scale a⁻¹ z from funext (cone_sign_split_eval_identity Q z a)]
  rw [complex_sign_to_zmod2]
  exact evaluation_divisibility_monotone im_lower_bound_relaxation (cone_inv_membership h_size_param (degree_bound_aeval_2 h_size_param w hw (poly_degree_monotone_algebraic_independence_bounding hle hB)))

end bounded_height_framework.height_bound_conjectures_2.Cone.cone_height_bounds
