import Proofs.hypothesis_chain_props

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma subalgebra_elem_in_prime_ideal {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ subalgebra_localization_denominators A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma prime_ideal_mul_closed {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ subalgebra_localization_denominators A q) (hx' : x' ∈ subalgebra_localization_denominators A q) : x * x' ∈ subalgebra_localization_denominators A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma prime_ideal_pow_closed {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ subalgebra_localization_denominators A q) (m : ℕ) : x ^ m ∈ subalgebra_localization_denominators A q := by
  induction m with
  | zero => simpa using subalgebra_elem_in_prime_ideal (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact prime_ideal_mul_closed ih hx

private lemma vandermonde_scalar_pullout {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    distance_p1X_2L (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * distance_p1X_2L y := by
  simp only [distance_p1X_2L, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def fin_index_pair_equiv (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma fin_index_pair_equiv_zero (m d : ℕ) : fin_index_pair_equiv m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [fin_index_pair_equiv, finProdFinEquiv]))

private def extend_generating_set (W : auxiliary_polynomial_system_height_bound_transcendence k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : auxiliary_polynomial_system_height_bound_transcendence k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (fin_index_pair_equiv W.M d j).1 * y (fin_index_pair_equiv W.M d j).2.succ
  x_zero := by simp [fin_index_pair_equiv_zero, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  adjoin_eq_top_4 := by
    rw [eq_top_iff, ← W.adjoin_eq_top_4, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(fin_index_pair_equiv W.M d).symm (a, 0), by simp [h1]⟩

private def var_as_single (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((fin_index_pair_equiv m d).symm (a, i'))) i

private lemma grid_variable_is_homogeneous_degree_one (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (var_as_single (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem main_smooth_transcendence_to_maximal_property : opaque_prop_definition := by
  intro nonvanishing_log_representation k K _ _ _ _ n d y ⟨W⟩ pred_trace hy h0 h1
  let Y₀ := extend_generating_set W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => distance_p1X_2L (var_as_single W.M d a)
  have hx : ∀ a i, Y₀.x ((fin_index_pair_equiv W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, extend_generating_set]
  have frame_derivative_formula : ∀ a i, aeval Y₀.x (var_as_single W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [var_as_single, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [var_as_single, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have complex_sign_to_zmod2 : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * distance_p1X_2L y := fun a => by
    rw [← vandermonde_scalar_pullout]
    simp only [g, distance_p1X_2L, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← frame_derivative_formula a i, ← frame_derivative_formula a j]
    exact map_sub _ _ _
  have sieve_nonzero_cond : distance_p1X_2L y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (grid_variable_is_homogeneous_degree_one _ _ _ _).sub (grid_variable_is_homogeneous_degree_one _ _ _ _)
  obtain ⟨Y, hY⟩ := nonvanishing_log_representation k K Y₀ n (W.M + 1) D g pred_trace hhom
    ⟨0, by rw [complex_sign_to_zmod2]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) sieve_nonzero_cond⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, h_deformation, -, bound_monotone_exponent, h_equiv⟩ := hb q hq
  set p := fin_index_pair_equiv W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((fin_index_pair_equiv W.M d).symm_apply_apply b₀).symm
  have opaque_theorem_in_namespace_Y : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ subalgebra_localization_denominators (Y.local_deriv_bound b) q := fun j =>
    subalgebra_elem_in_prime_ideal (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_ratio_in_oval : ∀ j, y j / y p.2.succ ∈ subalgebra_localization_denominators (Y.local_deriv_bound b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact subalgebra_elem_in_prime_ideal (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((fin_index_pair_equiv W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ subalgebra_localization_denominators (Y.local_deriv_bound b) q := fun a => by
    have := hsub ((fin_index_pair_equiv W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ opaque_theorem_in_namespace_Y] at this
  have homogeneous_scaling_identity : distance_p1X_2L (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * distance_p1X_2L y := by
    rw [← vandermonde_scalar_pullout]; simp [div_eq_inv_mul]
  have h_min_gap : distance_p1X_2L (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [homogeneous_scaling_identity]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero opaque_theorem_in_namespace_Y)) sieve_nonzero_cond
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * distance_p1X_2L (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [complex_sign_to_zmod2, hxb, homogeneous_scaling_identity, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, opaque_theorem_in_namespace_Y]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, h_deformation, fun i => (hz i).2.2, p.2.succ, opaque_theorem_in_namespace_Y, h_ratio_in_oval, ?_, ?_⟩
  · have := h_equiv p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := prime_ideal_mul_closed bound_monotone_exponent (prime_ideal_pow_closed (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, h_min_gap]

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
