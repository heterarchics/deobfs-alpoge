import Proofs.integral_basis_bounds
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
open NumberField Finset
open Module (finrank)
open E (vector_field_and_frame_conditions)
open lie_adjugation_intertwining.contraction_like_map (ring_hom_extension_exists)
variable {K : Type} [Field K]
open E.ultrametric_frobenius_embedding mixedEmbedding
open scoped NNReal nonZeroDivisors IntermediateField
variable [NumberField K]
theorem instance_sc_implies [fast_growing_bounds_algebraic.T.Sc] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.list_extension_existence := fun d => ⟨d + 1 + (1 + (d + (1 + (1 + d) * d))) * d, fun F _ q 𝓛 a v hd q0 hq => by
  classical
  have le : ∀ l (i : F →+* ℂ) (y : 𝓞 F), (v l).ν (i y) ≤ 1 := fun l i y => valuation_extension_formula_galois_valuation_ramification _ (map_isIntegral_int i y.isIntegral_coe)
  have nn : ∀ l (n : ℕ), (v l).ν n = ‖(n : ℚ_[l])‖ := fun l n => by rw [← (v l).nm, map_natCast (v l).κ]
  have n1 : ∀ l (i : F →+* ℂ), (v l).ν (i ((l.1 ^ a l : ℕ) : 𝓞 F)) * (l.1 ^ a l : ℕ) = 1 := fun l i => by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast i, nn, Nat.cast_pow, Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow]
  obtain ⟨I, hI⟩ : ∃ I : Ideal (𝓞 F), ∀ x, x ∈ I ↔ ∀ l ∈ 𝓛, x ∈ nonvanishing_evaluation_set (v l).toVal (algebraMap F ℂ) (l.1 ^ a l) :=
    ⟨⨅ l ∈ 𝓛, _, fun x => (Submodule.mem_iInf _).trans (forall_congr' fun _ => Submodule.mem_iInf _)⟩
  have dvd_map : ∀ s : Finset Nat.Primes, ∀ l ∈ s, ((∏ l ∈ s, l.1 ^ a l : ℕ) : 𝓞 F) ∈ nonvanishing_evaluation_set (v l).toVal (algebraMap F ℂ) (l.1 ^ a l) :=
    fun s l c => Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (dvd_prod_of_mem _ c)) (n1 l _).le
  obtain ⟨u, w, e⟩ := Nat.Coprime.cast (R := 𝓞 F) (Nat.Coprime.prod_left fun (l : Nat.Primes) (c : l ∈ 𝓛) =>
    (l.2.coprime_iff_not_dvd.2 (hq l c)).pow_left (a l))
  have combined_index_type_admissible_pair_data_bundle : I ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, (hI _).2 (dvd_map 𝓛), Nat.cast_ne_zero.2
    (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ l.2.ne_zero)⟩
  obtain ⟨π, h_valuation_lt_one, pi_ne_zero_3, ⟨w', e'⟩, h_pi_prop⟩ := ideal_approximation_mod_q combined_index_type_admissible_pair_data_bundle (I.mul_mem_left u ((hI _).2 (dvd_map 𝓛))) q0
  replace e : π - 1 = q * (-w - w') := by linear_combination e - e'
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_span_singleton.2 h_valuation_lt_one
  have p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (mt Ideal.span_singleton_eq_bot.1 pi_ne_zero_3))
  rw [left_kernel_of_one_minus_eps, map_mul] at p h_pi_prop
  refine ⟨algebraMap F ℂ π, J.absNorm, (π : F).2, Nat.pos_of_ne_zero (right_ne_zero_of_mul p.ne'),
    (Nat.le_of_mul_le_mul_left h_pi_prop (Nat.pos_of_ne_zero (left_ne_zero_of_mul p.ne'))).trans (exponential_inequality_bound_algebraic_integer_cardinality hd),
    Nat.coprime_of_dvd fun r r1 r2 minimum_exponential_sum_implies_zero_derivative => ?_, ?_, fun l σ k c => ?_⟩
  · obtain ⟨P, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' r1 J r2
    have := Ideal.mem_comap.1 (k_leq_R_bound.ge (Ideal.mem_span_singleton_self _))
    rw [map_natCast] at this
    have := sub_mem (Ideal.dvd_span_singleton.1 (card_le_two_pow_T.trans (Dvd.intro_left _ left_kernel_of_one_minus_eps.symm)))
      (P.mem_of_dvd ((Nat.cast_dvd_cast minimum_exponential_sum_implies_zero_derivative).trans ⟨_, e⟩) this)
    exact bound_iterated.ne_top ((Ideal.eq_top_iff_one _).2 (by rwa [sub_sub_cancel] at this))
  · have := congrArg ((algebraMap F ℂ).comp (algebraMap (𝓞 F) F)) e
    rw [map_sub, map_one, map_mul, map_natCast] at this
    rw [show algebraMap F ℂ π - 1 = _ from this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact map_isIntegral_int (algebraMap F ℂ) (RingOfIntegers.isIntegral_coe _)
  obtain ⟨i, hi⟩ : ∃ i : F →+* ℂ, ∀ z, σ (algebraMap F ℂ z) = i z := ⟨σ.toRingHom.comp (algebraMap F ℂ), fun _ => rfl⟩
  have lo : ∀ y : 𝓞 F, (l ∈ 𝓛 → y ∈ nonvanishing_evaluation_set (v l).toVal (algebraMap F ℂ) (l.1 ^ a l)) → (v l).ν (i y) * l.1 ^ k = 1 →
      (v l).ν J.absNorm ≤ (v l).ν (i π) * l.1 ^ k := fun y one_le_y_x y2 => by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (left_kernel_of_one_minus_eps.ge (Ideal.mul_mem_mul ((hI (y * (∏ l ∈ 𝓛.erase l, l.1 ^ a l : ℕ))).2
      fun l' b => (eq_or_ne l' l).elim (fun g => by subst g; exact Ideal.mul_mem_right _ _ (one_le_y_x b)) fun g =>
        Ideal.mul_mem_left _ _ (dvd_map _ l' (mem_erase.2 ⟨g, b⟩))) J.absNorm_mem))
    have := congrArg (fun x : 𝓞 F => (v l).ν (i x) * l.1 ^ k) ht
    simp only [map_mul, map_natCast] at this
    have t1 : (v l).ν (∏ l ∈ 𝓛.erase l, l.1 ^ a l : ℕ) = 1 := (nn l _).trans (Padic.norm_natCast_eq_one_iff.2
      (Nat.Coprime.prod_right fun l' b => ((Nat.coprime_primes l.2 l'.2).2
        (Subtype.coe_ne_coe.2 (ne_of_mem_erase b).symm)).pow_right _))
    rw [t1, mul_one, mul_right_comm, y2, one_mul] at this
    exact this.trans_le (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ((v l).ν.nonneg _) (le l i t)) (by positivity))
  rw [hi]
  rcases c with ⟨rfl, c, ρ, c1, c2⟩ | ⟨rfl, c⟩
  · refine ⟨lo _ (fun _ => (n1 l _).le) (by rw [← Nat.cast_pow l.1 (a l) (α := ℝ)]; exact n1 l i), ?_⟩
    rw [← hi, show σ (algebraMap F ℂ π) = ρ (algebraMap F ℂ π) from c2 _ (π : F).2, (v l).iso ρ c1, ← Nat.cast_pow]
    exact (hI π).1 h_valuation_lt_one l c
  refine ⟨?_, by rw [pow_zero, mul_one]; exact le l i π⟩
  by_cases g : l ∈ 𝓛
  swap
  · exact lo 1 (fun b => (g b).elim) (by simp)
  obtain ⟨y, hy⟩ := not_forall.1 fun b => c ⟨g, ((v l).matrix_conjugate σ F inferInstance fun z m => by
    rw [show σ z = _ from hi ⟨z, m⟩]
    exact inst_mem_setOf (v l).toVal (algebraMap F ℂ) i l.2.ne_zero ((nn l _).trans_lt Padic.norm_p_lt_one) b ⟨z, m⟩).imp
      fun ρ t => ⟨t.1, fun z m => (t.2 z m).symm⟩⟩
  obtain ⟨one_le_y_x, y2⟩ := Classical.not_imp.1 hy
  have p' : (0 : ℝ) < (l.1 ^ a l : ℕ) := Nat.cast_pos.2 (Nat.pow_pos l.2.pos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 p') one_le_y_x
  refine lo (y ^ N) (fun _ => (le_div_iff₀ p').1 (le_of_eq_of_le ?_ hN.le)) ?_
  · simp only [map_pow]
  · simp only [map_pow, (le l i y).antisymm (not_lt.1 y2), one_pow, pow_zero, mul_one]⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
