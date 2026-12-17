import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.galois_unit_group_bounds
import Proofs.finite_group_cardinality
import Proofs.endomorphism_subgroup_transfer
import Proofs.neumann_series_quotients
import Proofs.permutation_action_invariants
import Proofs.galois_conductor_degree
import Proofs.galois_unit_logarithm_places
import Proofs.divisor_group_rank

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma restrict_endo_iterate_coeq {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((restrict_endomorphism_to_subgroup_galois_divisor_group φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((restrict_endomorphism_to_subgroup_galois_divisor_group φ H h) ^ (k + 1)) x : A)
        = (((restrict_endomorphism_to_subgroup_galois_divisor_group φ H h) ^ k) (restrict_endomorphism_to_subgroup_galois_divisor_group φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma gal_action_iterate_coeq (σ : Gal(M/K)) (k : ℕ) (x : Additive (image_of_oeM_units M)) :
    ((((((endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ)) ^ k) x).toMul :
      image_of_oeM_units M) : Mˣ) : M) = (σ ^ k) (((x.toMul : image_of_oeM_units M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ)) ^ (k + 1)) x).toMul :
          image_of_oeM_units M) : Mˣ) : M)
        = ((((((endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ)) ^ k)
            (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ) x)).toMul :
            image_of_oeM_units M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : image_of_oeM_units M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : image_of_oeM_units M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem galois_rep_order_and_determinant (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    finite_kernel_image_at_n (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ)) (Module.finrank K M) ∧
      rational_cardinality_ratio (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ))
        (Module.finrank K M) = (2 ^ (complex_places_filter K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with n_def_2
  set σA := endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ) with h_sigma_2
  set σS := restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (degree_zero_divisors (InfinitePlace M))
    (permutation_preserves_mean_zero _) with h_sigma_in_s
  have hn : σ ^ n = 1 := by
    rw [n_def_2, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (gal_action_iterate_coeq σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, psi_continuous_on, hψ⟩ := galois_action_on_character_group σ
  set T := AddCommGroup.torsion (Additive (image_of_oeM_units M)) with newton_map
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set h_ball_choice := restrict_endomorphism_to_subgroup_galois_divisor_group σA T hT with threshold_x
  have : Finite T := divisor_group_torsion_finite
  have t_pow_le_truncation : h_ball_choice ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (restrict_endo_iterate_coeq σA T hT n t).trans (by rw [hA]; rfl)
  set prod_map_def : AddMonoid.End (degree_zero_divisors (InfinitePlace M) × T) := AddMonoidHom.prodMap σS h_ball_choice with h_witness_63
  set Φ : degree_zero_divisors (InfinitePlace M) × T →+ Additive (image_of_oeM_units M) := ψ.coprod T.subtype with def_phi
  have hΦ : ∀ p, Φ (prod_map_def p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((h_ball_choice t : T) : Additive (image_of_oeM_units M)) = σA (ψ f + (t : Additive (image_of_oeM_units M)))
    rw [map_add, psi_continuous_on f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (image_of_oeM_units M)) = 0 := h
    have h1 : ψ f = -(t : Additive (image_of_oeM_units M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (image_of_oeM_units M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with h_normalized_height
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨prod_map_def p, hΦ p⟩
  set f_cod_restrict := restrict_endomorphism_to_subgroup_galois_divisor_group σA H hH with h_mem_filter_2
  have : H.FiniteIndex := by
    have := divisor_group_finite_index_range ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [def_phi]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [def_phi]⟩
  obtain ⟨h_sum_bound_32, h_remainder_bound⟩ := end_power_subgroup_transfer σA n hA H f_cod_restrict (fun _ => rfl)
  let e : (degree_zero_divisors (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (prod_map_def a) = f_cod_restrict (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := equivariant_endo_quotient_iso prod_map_def f_cod_restrict n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := product_endo_quotient_decomposition σS h_ball_choice prod_map_def (fun _ => rfl) n
  obtain ⟨⟨valuation_subring_integral, analytic_approx⟩, h_q_exists_3⟩ := finite_order_endomorphism_properties h_ball_choice n t_pow_le_truncation
  obtain ⟨⟨hS0, hS1⟩, q_in_set⟩ := galois_zpowers_conductor_degree_relation σ hσ
  let pair_zero_eq_encode_decode_state : quotient_ker_one_minus_sigma_mod_range f_cod_restrict n ≃ quotient_ker_one_minus_sigma_mod_range σS n × quotient_ker_one_minus_sigma_mod_range h_ball_choice n := (e0.symm.trans p0).toEquiv
  let f1 : quotient_ker_sum_mod_range_one_minus_sigma f_cod_restrict n ≃ quotient_ker_sum_mod_range_one_minus_sigma σS n × quotient_ker_sum_mod_range_one_minus_sigma h_ball_choice n := (e1.symm.trans p1).toEquiv
  have hfH : finite_kernel_image_at_n f_cod_restrict n := ⟨Finite.of_equiv _ pair_zero_eq_encode_decode_state.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨h_sum_bound_32.mp hfH, ?_⟩
  rw [← h_remainder_bound, ← q_in_set]
  have c0 : Nat.card (quotient_ker_one_minus_sigma_mod_range f_cod_restrict n) = Nat.card (quotient_ker_one_minus_sigma_mod_range σS n) * Nat.card (quotient_ker_one_minus_sigma_mod_range h_ball_choice n) := by
    rw [Nat.card_congr pair_zero_eq_encode_decode_state, Nat.card_prod]
  have c1 : Nat.card (quotient_ker_sum_mod_range_one_minus_sigma f_cod_restrict n) = Nat.card (quotient_ker_sum_mod_range_one_minus_sigma σS n) * Nat.card (quotient_ker_sum_mod_range_one_minus_sigma h_ball_choice n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (quotient_ker_sum_mod_range_one_minus_sigma h_ball_choice n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := quotient_ker_sum_mod_range_one_minus_sigma h_ball_choice n)).ne'
  have hb : (Nat.card (quotient_ker_one_minus_sigma_mod_range h_ball_choice n) : ℚ) = Nat.card (quotient_ker_sum_mod_range_one_minus_sigma h_ball_choice n) := (div_eq_one_iff_eq hd).mp h_q_exists_3
  unfold rational_cardinality_ratio
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
