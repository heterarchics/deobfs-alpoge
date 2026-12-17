module
public import Proofs.power_series_hom_ext
public import Proofs.transcendental_valuation_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open bounded_height_framework.V

namespace power_series_hom_extension

section Point
variable {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
  exact map_zero z.φ

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem ha hb), val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, ← map_mul]
  rfl

private theorem val_subtraction {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (z.A.sub_mem ha hb), val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, ← map_sub]
  rfl

private theorem val_finprod {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
    exact map_one z.φ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (h i (Finset.mem_insert_self i s))
        (z.A.prod_mem fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

private theorem teichmuller_coeff_map {A : Type} (H : MvPolynomial A L) (β : A →₀ ℕ) :
    (one_point_to_dual z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [one_point_to_dual, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

private theorem map_subtype_commutes_with_phi {A : Type} (p : MvPolynomial A z.A) :
    one_point_to_dual z (MvPolynomial.map z.A.subtype p) = MvPolynomial.map z.φ p := by
  ext β
  rw [teichmuller_coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact val_agrees_with_phi_valuation_filtration_derivatives z (p.coeff β).2

end Point

private theorem ring_hom_commutes_with_valuation_subdomain_properties {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℕ → R)
    (D : ℕ) :
    f (hankel_determinant a D) = hankel_determinant (fun m => f (a m)) D := by
  rw [hankel_determinant, hankel_determinant, RingHom.map_det]
  congr 1

private theorem aeval_commutes_with_mapped {L F E A : Type} [Field L] [Field F] [Field E] [Algebra F E]
    (z : valuation_data_diophantine_approximation_framework_2 L F) (v : A → E) (a : ℕ → MvPolynomial A L)
    (ha : ∀ m, a m ∈ (MvPolynomial.map (σ := A) z.A.subtype).range) (D : ℕ) :
    MvPolynomial.aeval v (one_point_to_dual z (hankel_determinant a D)) =
      hankel_determinant (fun m => MvPolynomial.aeval v (one_point_to_dual z (a m))) D := by
  choose a' ha' using fun m => RingHom.mem_range.1 (ha m)
  have h1 : hankel_determinant a D = MvPolynomial.map z.A.subtype (hankel_determinant a' D) := by
    rw [ring_hom_commutes_with_valuation_subdomain_properties]
    simp only [ha']
  let Ψ : MvPolynomial A z.A →+* E :=
    (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map z.φ)
  have h2 : ∀ p, MvPolynomial.aeval v (one_point_to_dual z (MvPolynomial.map z.A.subtype p)) = Ψ p :=
      fun p => by
    rw [map_subtype_commutes_with_phi]
    rfl
  rw [h1, h2, ring_hom_commutes_with_valuation_subdomain_properties]
  congr 1
  funext m
  rw [← ha' m, h2]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)} {z : valuation_data_diophantine_approximation_framework_2 P.L F}

omit [NumberField F] in
private theorem coeff_poly_in_set (h_intro_var_13 : ∀ a, ∀ f ∈ z.A, derived_automorphism P a f ∈ z.A)
    (hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion P f m ∈ (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) z.A.subtype).range := by
  have step : ∀ p ∈ (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) z.A.subtype).range,
      mv_polynomial_derivation_lift P p ∈ (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) z.A.subtype).range := by
    rintro _ ⟨p, rfl⟩
    refine Subring.sum_mem _ fun a _ =>
      Subring.mul_mem _ ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
        (Subring.sum_mem _ fun β _ => ?_)
    have hc : derived_automorphism P a ((MvPolynomial.map z.A.subtype p).coeff β) ∈ z.A := by
      rw [MvPolynomial.coeff_map]
      exact h_intro_var_13 a _ (p.coeff β).2
    exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, MvPolynomial.map_monomial _ _ _⟩
  have it : ∀ n, (mv_polynomial_derivation_lift P)^[n] (MvPolynomial.C f) ∈
      (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) z.A.subtype).range := by
    intro n
    induction n with
    | zero => exact ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.map_C _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  rw [partial_derivative_coeff_test_matrix_bilinear_expansion, MvPolynomial.smul_eq_C_mul]
  exact Subring.mul_mem _ ⟨MvPolynomial.C ⟨_, hinv m⟩, MvPolynomial.map_C _ _⟩ (it m)

end power_series_hom_extension

open power_series_hom_extension in
theorem power_series_hom_extension_instance : power_series_hom_extension := by
  intro F K _ _ _ _ 𝓑 y H q P z v S fixed_element_is_scalar prime_avoid_divisibility heval hcoeff homogeneous_poly_deriv_at_zero
  have h_intro_var_13 : ∀ a, ∀ f ∈ z.A, derived_automorphism P a f ∈ z.A := fun a f hf => (homogeneous_poly_deriv_at_zero ⟨f, hf⟩).choose a
  have h_aeval_eq_4 : ∀ (f : P.L) (hf : f ∈ z.A),
      PowerSeries.derivative (R := AlgebraicClosure F) (S ⟨f, hf⟩) =
        ∑ a, PowerSeries.C (v a) * S ⟨_, h_intro_var_13 a f hf⟩ :=
    fun f hf => (homogeneous_poly_deriv_at_zero ⟨f, hf⟩).choose_spec
  have hx : ∀ j, ∀ f ∈ (q j).1,
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = valuation_apply_x (q j) f :=
    fun j f hf => heval.mem (.inl j) f hf
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((fixed_element_is_scalar j).2.2 𝓑.t (Or.inl rfl)).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _)
      ((fixed_element_is_scalar j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have logHeight_nat_bound : ∀ n : ℕ, (n : P.L) ∈ z.A ∧ z.val (n : P.L) = n := fun n => by
    have := heval.const (n : F)
    rwa [map_natCast] at this
  have h_nodal_eq_map : ∀ e,
      characteristic_polynomial_value P e ∈ z.A ∧ z.val (characteristic_polynomial_value P e) = ∏ j, ((e : F) - valuation_apply_x (q j) 𝓑.t) := fun e => by
    have hm : ∀ j ∈ Finset.univ, (e : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j _ =>
      z.A.sub_mem (logHeight_nat_bound e).1 (hx j _ (ht j)).1
    refine ⟨z.A.prod_mem hm, ?_⟩
    rw [characteristic_polynomial_value, val_finprod z _ _ hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [val_subtraction z (logHeight_nat_bound e).1 (hx j _ (ht j)).1, (logHeight_nat_bound e).2, (hx j _ (ht j)).2]
  have h_z_nonzero : z.val (characteristic_polynomial_value P 0) ≠ 0 := by
    rw [(h_nodal_eq_map 0).2]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      sub_ne_zero.2 (prime_avoid_divisibility.2.1 j 0 (Nat.zero_le _)).symm
  have h0 : characteristic_polynomial_value P 0 ≠ 0 := fun h => h_z_nonzero (by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have hquot : ∀ e, characteristic_polynomial_value P e / characteristic_polynomial_value P 0 ∈ z.A := fun e => by
    rw [div_eq_mul_inv]
    exact z.A.mul_mem (h_nodal_eq_map e).1 (heval.inv _ (h_nodal_eq_map 0).1 h_z_nonzero)
  have hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A := fun m =>
    heval.inv _ (logHeight_nat_bound _).1 (by rw [(logHeight_nat_bound _).2]; exact_mod_cast Nat.factorial_ne_zero m)
  let ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F) := fun j => S.comp
    { toFun := fun f => ⟨P.x (.inl j) f, (hx j f f.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hψ : ∀ j (f : (q j).1), ψ j f = S ⟨P.x (.inl j) f, (hx j f f.2).1⟩ := fun j f => rfl
  let u : 𝓑.witt_polynomial_data_index_type → PowerSeries (AlgebraicClosure F) := fun j => ψ j ⟨𝓑.t, ht j⟩
  let φ : ℕ → PowerSeries (AlgebraicClosure F) := fun e => S ⟨_, hquot e⟩
  set V : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun j b => one_point_coords P (.inl j) b with hV
  have det_bound_divisibility : V.det ≠ 0 := by
    let ideal_zero_set_complex_height_admissible_measure : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type z.A :=
      Matrix.of fun j b => ⟨P.x (.inl j) (𝓑.s b), (hx j _ (hs j b)).1⟩
    have e1 : V.det = z.A.subtype ideal_zero_set_complex_height_admissible_measure.det := by
      rw [RingHom.map_det]
      rfl
    have e2 : z.φ ideal_zero_set_complex_height_admissible_measure.det = (Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b)).det := by
      rw [RingHom.map_det]
      congr 1
      ext j b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ideal_zero_set_complex_height_admissible_measure]
      rw [← val_agrees_with_phi_valuation_filtration_derivatives z, (hx j _ (hs j b)).2]
    intro h
    apply prime_avoid_divisibility.2.2
    rw [← e2, e1] at *
    have : ideal_zero_set_complex_height_admissible_measure.det = 0 := by simpa using h
    rw [this, map_zero]
  have inv_mul_ne_zero : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit det_bound_divisibility)
  have h_derived_aut_eq : ∀ a j, derived_automorphism P a (P.x (.inl j) 𝓑.t) = V⁻¹ a j := fun a j => by
    rw [transcendental_valuation_derivations.matrix_inverse_coefficient_formula, 𝓑.det_t_eq_one, map_one, mul_one]
  have hdu : ∀ j, PowerSeries.derivative (R := AlgebraicClosure F) (u j) =
      ∑ a, PowerSeries.C (v a) * S ⟨_, h_intro_var_13 a _ (hx j _ (ht j)).1⟩ := fun j => h_aeval_eq_4 _ _
  refine ⟨ψ, u, φ, fun j h => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    rw [hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]
    have : partial_derivative_coeff_test_matrix_bilinear_expansion P (P.x (.inl j) f) 0 =
        MvPolynomial.map z.A.subtype (MvPolynomial.C ⟨_, (hx j f f.2).1⟩) := by
      simp [partial_derivative_coeff_test_matrix_bilinear_expansion]
    rw [this, map_subtype_commutes_with_phi, MvPolynomial.map_C, MvPolynomial.aeval_C, ← val_agrees_with_phi_valuation_filtration_derivatives z,
      (hx j f f.2).2]
  · intro j f h
    rw [hψ, hψ, h_aeval_eq_4, hdu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (⟨_, h_intro_var_13 a _ (hx j f f.2).1⟩ : z.A) =
        ⟨_, (hx j _ h).1⟩ * ⟨_, h_intro_var_13 a _ (hx j _ (ht j)).1⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      rw [h_derived_aut_eq, transcendental_valuation_derivations.matrix_inverse_coefficient_formula, mul_comm]
    rw [this, map_mul]
    ring
  · intro b h
    have hsum : ∀ a,
        (∑ j, (⟨_, h_intro_var_13 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) =
          if a = b then 1 else 0 := by
      intro a
      apply Subtype.ext
      have : (V⁻¹ * V) a b = ∑ j, V⁻¹ a j * P.x (.inl j) (𝓑.s b) := by
        simp [Matrix.mul_apply, hV, one_point_coords]
      rw [inv_mul_ne_zero, Matrix.one_apply] at this
      push_cast
      simp only [h_derived_aut_eq]
      rw [← this]
      split_ifs <;> rfl
    calc ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)
        = ∑ a, PowerSeries.C (v a) * S (∑ j,
            (⟨_, h_intro_var_13 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) := by
          simp_rw [hdu, Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hψ]
          ring
      _ = PowerSeries.C (v b) := by
          simp_rw [hsum, apply_ite S, map_one, map_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro e _
    have hS : ∀ e, S ⟨_, (h_nodal_eq_map e).1⟩ =
        ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j) := fun e => by
      have : (⟨_, (h_nodal_eq_map e).1⟩ : z.A) = ∏ j, ((e : z.A) - ⟨_, (hx j _ (ht j)).1⟩) := by
        apply Subtype.ext
        simp [characteristic_polynomial_value]
      rw [this, map_prod]
      simp only [map_sub, map_natCast]
      rfl
    have h1 : ∏ j, -u j = S ⟨_, (h_nodal_eq_map 0).1⟩ := by
      rw [hS]
      simp
    rw [h1, ← map_mul, ← hS]
    congr 1
    apply Subtype.ext
    exact div_mul_cancel₀ _ h0
  · intro e _ D
    rw [normalized_derivation_polynomial, aeval_commutes_with_mapped z v _ (fun m => coeff_poly_in_set h_intro_var_13 hinv (hquot e) m)]
    congr 1
    funext m
    exact (hcoeff ⟨_, hquot e⟩ m).symm

end valuation_height_bounds_4.heights_valuations_kahler
