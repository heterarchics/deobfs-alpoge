module

public import Proofs.approximation_map_existence_3
public import Proofs.inner_product_quadratic_bounds
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.crt_encoding_and_basis
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem crt_decomposition_unique {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have boolean_component_weight := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have global_presentation_existence_conjecture_trivial := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt global_presentation_existence_conjecture_trivial] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem basis_repr_sum_coefficient {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem injective_encoding_mod_prime_power (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
      (Q : product_finite_type → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → vec_mod_q w.D q),
      Function.Injective dec ∧ uniform_random_variable (shifted_pair (fun o i => E i o) Q) ∧
        w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.twisted_module_map 1 X) ∧
        probability_x (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with h_m_def
  let upper_unipotent_map : Unit → product_finite_type → vec_mod_q w.D q := fun _ => X
  have h_det_unit : uniform_random_variable fun o (α : Unit) => upper_unipotent_map α o :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX (Equiv.funUnique Unit (vec_mod_q w.D q)).symm
  obtain ⟨F, Q', affine_theta_formula, -, ht_result⟩ := multi_basis_approximation_mod_m (m := m) (fun _ : Unit => w.basis_poly_term 1) (q := fun _ => q) h_det_unit
    (Z := fun _ : product_finite_type => ()) (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.loc_const ()) (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.indep_trivial h_det_unit.1)
    (fun _ => hm)
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hP n
  let approximation_property_circuit_complexity_encoding := Equiv.ofBijective _ hb
  have hinv : ∀ x, approximation_property_circuit_complexity_encoding.symm (basis_evaluation_map (w.basis_poly_term 1) poly_ring x) = x := fun x => approximation_property_circuit_complexity_encoding.symm_apply_apply x
  let G : (Unit → vec_mod_q w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => basis_evaluation_map (w.basis_poly_term 1) poly_ring (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (approximation_property_circuit_complexity_encoding.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (approximation_property_circuit_complexity_encoding.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F () o) i.2)
      fun o => Q' () o) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map affine_theta_formula G
  have cone_satisfaction : ∀ o, lift_vec_to_O (w.basis_poly_term 1) (X o) = lift_vec_to_O (w.basis_poly_term 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.basis_poly_term 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.basis_poly_term 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, basis_repr_rounding, basis_repr_sum_coefficient,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by
    unfold main_construction_data_additive_combinatorics_sieve.sieve_map_definition
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F () o) i.2, fun o => Q' () o,
    fun p j => (((approximation_property_circuit_complexity_encoding.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (approximation_property_circuit_complexity_encoding.symm fun τ => p₁.1 ((), τ)) j = (approximation_property_circuit_complexity_encoding.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => crt_decomposition_unique (congrFun h12 j)
    have h1 : (approximation_property_circuit_complexity_encoding.symm fun τ => p₁.1 ((), τ)) = approximation_property_circuit_complexity_encoding.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have h_coeff_eq_5 := approximation_property_circuit_complexity_encoding.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun h_coeff_eq_5 τ
  · convert h_lift_preserves_pair using 1
  · convert entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst h_lift_preserves_pair using 1
  · have hsub : ∀ o, basis_evaluation_map (w.basis_poly_term 1) poly_ring (F () o) τ' ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 X o) →
        lift_vec_to_O (w.basis_poly_term 1) (X o) ≠ lift_vec_to_O (w.basis_poly_term 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.basis_poly_term 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.ring_hom_map P hP n) (τ' • lift_vec_to_O (w.basis_poly_term 1) (X o))
      rw [heq]
      change _ = poly_ring τ' (lift_vec_to_O (w.basis_poly_term 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.basis_poly_term 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [ring_hom_map_basis_expansion]
      simp only [basis_evaluation_map, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (ht_result ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((approximation_property_circuit_complexity_encoding.symm fun τ => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        lift_vec_to_O (w.basis_poly_term 1) (X o) ≠ lift_vec_to_O (w.basis_poly_term 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.basis_poly_term 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := cone_satisfaction o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (approximation_property_circuit_complexity_encoding.symm fun τ => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (ht_result ())

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.crt_encoding_and_basis
