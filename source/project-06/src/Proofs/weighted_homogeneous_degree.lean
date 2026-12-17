import Proofs.weighted_poly_irreducibility_2
import Proofs.valuation_derivative_laws

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial
open D (complex_p_adic_instances rename_to_fin3_fin2_root_height_bounds_3 nnreal_weighted_index eval_polynomial_at_pair coeff_derivative_sum)

namespace ideal_membership_statement

section
variable {K : Type} [Field K]

theorem wt_le_a {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem scaled_degree_bound_weighted_homogeneous_hom_properties {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := wt_le_a hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem hom_ring_hom_eval_formula {L : Type} [Field L] (f : complex_p_adic_instances K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      eval_polynomial_at_pair (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [eval_polynomial_at_pair, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := scaled_degree_bound_weighted_homogeneous_hom_properties (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem hom_eval_formula {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * eval_polynomial_at_pair u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := hom_ring_hom_eval_formula (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem hom_is_weighted_homogeneous (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := scaled_degree_bound_weighted_homogeneous_hom_properties (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : complex_p_adic_instances K) ^ k).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (k * tag_of (weight_vector_irreducibility_height_bounds_3 a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [tag_of, weight_vector_irreducibility_height_bounds_3]
  simp
  ring

theorem x2_pow_d_divides_hom {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : complex_p_adic_instances K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := scaled_degree_bound_weighted_homogeneous_hom_properties hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem hom_zero_x (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem hom_additive (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem hom_monomial_formula (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : complex_p_adic_instances K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem additive_weighted_homogeneous_hom_properties_2 (a N : ℕ) (G H : K[X][X]) : weighted_homogenization_irreducibility_height_bounds a N (G + H) = weighted_homogenization_irreducibility_height_bounds a N G + weighted_homogenization_irreducibility_height_bounds a N H := by
  unfold weighted_homogenization_irreducibility_height_bounds
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem monomial_formula_weighted_homogeneous_hom_properties (a N i j : ℕ) (k : K) :
    weighted_homogenization_irreducibility_height_bounds a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold weighted_homogenization_irreducibility_height_bounds
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem derivative_additive_root_height_bounds_3_4 (u v : K[X][X]) : coeff_derivative_sum (u + v) = coeff_derivative_sum u + coeff_derivative_sum v := by
  unfold coeff_derivative_sum
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem monomial_is_derivative (i : ℕ) (c : K[X]) : coeff_derivative_sum (monomial i c) = monomial i (derivative c) := by
  unfold coeff_derivative_sum
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem identity_weighted_homogeneous_hom_properties (a N : ℕ) (G : K[X][X]) : rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a N G) = hom a N (2 * N * (a * N)) G := by
  rw [weighted_homogenization_irreducibility_height_bounds, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem pderiv_identity (a N : ℕ) (G : K[X][X]) :
    rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (weighted_homogenization_irreducibility_height_bounds a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [additive_weighted_homogeneous_hom_properties_2, map_add, map_add, hG, hH, derivative_add, hom_additive]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, additive_weighted_homogeneous_hom_properties_2, map_add, map_add, hc, hd, derivative_add, hom_additive]
    | monomial j k =>
      have main_conjunction_third_group_holds : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [monomial_formula_weighted_homogeneous_hom_properties, derivative_monomial, main_conjunction_third_group_holds]
      rcases n with _ | n
      · simp [hom_zero_x]
      · rw [Nat.add_sub_cancel, hom_monomial_formula]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem pderiv_zero_homogeneous_hom_eval (a N : ℕ) (G : K[X][X]) :
    rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 0 (weighted_homogenization_irreducibility_height_bounds a N G)) = hom a N (2 * N * (a * N) - 2 * N) (coeff_derivative_sum G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [additive_weighted_homogeneous_hom_properties_2, map_add, map_add, hG, hH, derivative_additive_root_height_bounds_3_4, hom_additive]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, additive_weighted_homogeneous_hom_properties_2, map_add, map_add, hc, hd, ← hom_additive, ← derivative_additive_root_height_bounds_3_4]
    | monomial j k =>
      rw [monomial_formula_weighted_homogeneous_hom_properties, monomial_is_derivative, derivative_monomial]
      rcases j with _ | j
      · simp [hom_zero_x]
      · rw [Nat.add_sub_cancel, hom_monomial_formula]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem constructed_poly_weighted_homogeneous {a N : ℕ} {G : K[X][X]} (hG : nnreal_weighted_index a (a * N : ℕ) G) :
    (weighted_homogenization_irreducibility_height_bounds a N G).IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) (2 * N * (a * N)) := by
  rw [weighted_homogenization_irreducibility_height_bounds, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast wt_le_a hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) (k * weight_vector_irreducibility_height_bounds_3 a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (weight_vector_irreducibility_height_bounds_3 a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [weight_vector_irreducibility_height_bounds_3]
  simp
  rw [hm]
  ring

theorem ring_hom_commutes_with_hom_map {L : Type} [CommRing L] (f : complex_p_adic_instances K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (rename_to_fin3_fin2_root_height_bounds_3 K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.rename_to_fin3_fin2_root_height_bounds_3]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.rename_to_fin3_fin2_root_height_bounds_3]

theorem dehomogenized_map_eval {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    eval_polynomial_at_pair ((eval_C0 C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [eval_C0, eval_polynomial_at_pair]
  | add p q hp hq =>
    rw [eval_C0, map_add, Polynomial.map_add, ← eval_C0, ← eval_C0, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [eval_polynomial_at_pair]
  | mul_X p j hp =>
    rw [eval_C0, map_mul, Polynomial.map_mul, ← eval_C0, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [eval_polynomial_at_pair, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem eval_weighted_homogeneous_scaling_weighted_homogeneous_hom_properties {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev fraction_ring_of_poly_ring (K : Type) [Field K] := FractionRing (complex_p_adic_instances K)

theorem algebra_map_poly_to_fraction_ring_injective : Function.Injective (algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K)) := IsFractionRing.injective _ _

theorem variable_nonzero_in_fraction_ring_weighted_homogeneous_hom_properties (v : Fin 3 × Fin 2) : algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K)), algebra_map_poly_to_fraction_ring_injective.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem hom_of_weighted_homogeneous_dehom {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) e)
    (hw : nnreal_weighted_index a n (eval_C0 C0)) (he : 2 * (N : ℤ) * n ≤ e) : rename_to_fin3_fin2_root_height_bounds_3 K C0 = hom a N e (eval_C0 C0) := by
  apply algebra_map_poly_to_fraction_ring_injective
  have hX := variable_nonzero_in_fraction_ring_weighted_homogeneous_hom_properties (K := K) (2, 0)
  rw [hom_ring_hom_eval_formula _ hw he hX, dehomogenized_map_eval, ring_hom_commutes_with_hom_map]
  set W := algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K) (MvPolynomial.X (2, 0))
  have existence_special_eigenvector : (fun j : Fin 3 => algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ weight_vector_irreducibility_height_bounds_3 a N j * ![algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [weight_vector_irreducibility_height_bounds_3, W] <;> field_simp
  rw [existence_special_eigenvector, eval_weighted_homogeneous_scaling_weighted_homogeneous_hom_properties _ hC]

theorem hom_multiplicative_adic_power_series_hom {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : nnreal_weighted_index a n u) (boolean_component_weight : nnreal_weighted_index a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (coroot_commutes_with_other_e : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : nnreal_weighted_index a (n + n') (u * v) := (D.auxiliary_weight_bounds_hold K a).1 _ _ _ _ hu boolean_component_weight
  apply algebra_map_poly_to_fraction_ring_injective
  have hX := variable_nonzero_in_fraction_ring_weighted_homogeneous_hom_properties (K := K) (2, 0)
  rw [map_mul, hom_ring_hom_eval_formula _ huv (by push_cast; linarith) hX, hom_ring_hom_eval_formula _ hu he hX, hom_ring_hom_eval_formula _ boolean_component_weight coroot_commutes_with_other_e hX,
    Polynomial.map_mul]
  simp only [eval_polynomial_at_pair, Polynomial.eval_mul]
  ring

theorem hom_power_X_shift {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply algebra_map_poly_to_fraction_ring_injective
  have hX := variable_nonzero_in_fraction_ring_weighted_homogeneous_hom_properties (K := K) (2, 0)
  rw [map_mul, hom_ring_hom_eval_formula _ hu (by push_cast; linarith) hX, hom_ring_hom_eval_formula _ hu he hX, map_pow]
  ring

theorem frobenius_like_identity_weighted_homogeneous_root_height_bounds_3 {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0) -
      (e : complex_p_adic_instances K) * MvPolynomial.X (2, 1) * rename_to_fin3_fin2_root_height_bounds_3 K W ^ p =
      MvPolynomial.X (2, 0) ^ p * rename_to_fin3_fin2_root_height_bounds_3 K C0 + rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have logHeight_nat_bound : ∀ n : ℕ, ((n : complex_p_adic_instances K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_e_eq_zero := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, weight_vector_irreducibility_height_bounds_3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_e_eq_zero
  have hE := congrArg (rename_to_fin3_fin2_root_height_bounds_3 K) h_e_eq_zero
  simp only [map_add, map_mul, map_natCast, D.rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, logHeight_nat_bound] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.rename_to_fin3_fin2_root_height_bounds_3]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end ideal_membership_statement

end bounded_height_framework.irreducibility_height_bounds
