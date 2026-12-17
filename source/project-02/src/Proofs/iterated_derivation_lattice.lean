import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace iterated_derivation_properties

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem iterated_derivation_additive_iterated_derivation_properties_3 (n : ℤ) (a : Derivation ℤ F F) (f g : F) : twisted_derivation_apply_lattice_reduction_core X n a (f + g) = twisted_derivation_apply_lattice_reduction_core X n a f + twisted_derivation_apply_lattice_reduction_core X n a g := by
  unfold twisted_derivation_apply_lattice_reduction_core
  rw [map_add]
  ring

theorem generalized_iterated_derivation_additive {n : ℤ} {z : F} {P : valuation_subring_data_reduced_basis_valuation k F}
    (bound_add_diophantine_approximation_bounds_7 : ∀ i f g, P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g) (i : ℤ) (f g : F) :
    dual_coefficient_map X n z P i (f + g) = dual_coefficient_map X n z P i f + dual_coefficient_map X n z P i g := by
  unfold dual_coefficient_map
  rw [add_div, bound_add_diophantine_approximation_bounds_7]

theorem valuation_coeff_sub {z : F} {P : valuation_subring_data_reduced_basis_valuation k F}
    (bound_add_diophantine_approximation_bounds_7 : ∀ i f g, P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g) (i : ℤ) (f g : F) :
    P.basis_enum z i (f - g) = P.basis_enum z i f - P.basis_enum z i g := by
  have h := bound_add_diophantine_approximation_bounds_7 i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem vanishing_of_low_order_coefficient {n : ℤ} {z : F} {P : valuation_subring_data_reduced_basis_valuation k F} (independent_on_Z : ∀ i f, P.upper_tail_sup i f ↔ ∀ l < i, P.basis_enum z l f = 0)
    (gauss_valuation_on_polynomials : ∀ (n i : ℤ) q, P.upper_tail_sup (i - n * X.K P) q ↔ P.upper_tail_sup i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.upper_tail_sup (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : dual_coefficient_map X n z P l f = 0 := by
  have h := (gauss_valuation_on_polynomials n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (independent_on_Z _ _).1 h l hl

theorem order_membership_of_orthogonal_family {n : ℤ} {z : F} {P : valuation_subring_data_reduced_basis_valuation k F}
    (bound_add_diophantine_approximation_bounds_7 : ∀ i f g, P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g)
    (hshift : ∀ (i j : ℤ) f, P.basis_enum z i (z ^ j * f) = P.basis_enum z (i - j) f)
    (hconst : ∀ i c, P.basis_enum z i (algebraMap k F c) = if i = 0 then c else 0)
    (independent_on_Z : ∀ i f, P.upper_tail_sup i f ↔ ∀ l < i, P.basis_enum z l f = 0)
    (gauss_valuation_on_polynomials : ∀ (n i : ℤ) q, P.upper_tail_sup (i - n * X.K P) q ↔ P.upper_tail_sup i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, dual_coefficient_map X n z P (neg_index_shift i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.upper_tail_sup (-(n * X.K P)) (e j - z ^ neg_index_shift j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, gauss_valuation_on_polynomials, independent_on_Z]
  intro l hl
  have hl' : l = neg_index_shift (-l - 1).toNat := by unfold neg_index_shift; omega
  have h1 : P.basis_enum z (l - neg_index_shift j) 1 = if l - neg_index_shift j = 0 then 1 else 0 := by simpa using hconst (l - neg_index_shift j) 1
  have h2 : P.basis_enum z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold dual_coefficient_map at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), valuation_coeff_sub bound_add_diophantine_approximation_bounds_7, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold neg_index_shift at *; omega) | simp

end iterated_derivation_properties

open iterated_derivation_properties in
theorem lattice_valuation_implies_extension : main_implication_7_lattice_reduction_core := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift every_mv_polynomial_is_bounded hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.upper_tail_sup 0 (a (z' P)) := by
    intro P hP h_product_bound_6
    have hp := P.valuation_uniformizer_val hL.h_val_surjective
    refine (((hO k F X d a hlift).2 P P.frame_K_of_other_place hp).2.1 (every_mv_polynomial_is_bounded.2 P h_product_bound_6) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => every_mv_polynomial_is_bounded.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_product_bound_6 : P ∈ D
    · rw [hz P h_product_bound_6]
      exact P.val_mono_valuation_algebraic_properties_3 (by omega) (every_mv_polynomial_is_bounded.1 P h_product_bound_6).2
    · exact P.val_mono_valuation_algebraic_properties_3 (by omega) (hnew P hP h_product_bound_6)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.upper_tail_sup (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      dual_coefficient_map X n (z' P) P l (twisted_derivation_apply_lattice_reduction_core X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, independent_on_Z, -, -, -, gauss_valuation_on_polynomials, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_product_bound_6 : P ∈ D
    · simp only [h_product_bound_6, ↓reduceIte] at hl
      exact vanishing_of_low_order_coefficient X independent_on_Z gauss_valuation_on_polynomials ((h1 N (by rw [hz P h_product_bound_6]; exact (every_mv_polynomial_is_bounded.1 P h_product_bound_6).2) _ f hf).2 n) hl
    · simp only [h_product_bound_6, ↓reduceIte, Nat.cast_zero] at hl
      exact vanishing_of_low_order_coefficient X independent_on_Z gauss_valuation_on_polynomials (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_product_bound_6) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      dual_coefficient_map X n (z' P) P (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e' P j)) - P.basis_enum (z' P) 1 (a (z' P)) * ((neg_index_shift j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨bound_add_diophantine_approximation_bounds_7, -, hshift, hconst, independent_on_Z, -, -, -, gauss_valuation_on_polynomials, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value P (hz' P hP)
    have hreg := order_membership_of_orthogonal_family X bound_add_diophantine_approximation_bounds_7 hshift hconst independent_on_Z gauss_valuation_on_polynomials hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ neg_index_shift j * X.D (z' P) ^ n) + z' P ^ neg_index_shift j * X.D (z' P) ^ n := by ring
    rw [hsplit, iterated_derivation_properties.iterated_derivation_additive_iterated_derivation_properties_3, generalized_iterated_derivation_additive X bound_add_diophantine_approximation_bounds_7, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (neg_index_shift j) (neg_index_shift j)]
    · simp
    · unfold neg_index_shift
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : valuation_subring_data_reduced_basis_valuation k F), P.upper_tail_sup (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.valuation_ring_membership k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := hτ
  unfold main_system_property_lattice_reduction_core trace_decomposition_lattice_reduction_core
  beta_reduce at hm1 exponential_inverse_for_level_two ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, exponential_inverse_for_level_two.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_power_eq_3 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_power_eq_3; unfold neg_index_shift; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold neg_index_shift; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e x j)) -
          x.basis_enum (z x) 1 (a (z x)) * ((neg_index_shift j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e' x j)) -
          x.basis_enum (z' x) 1 (a (z' x)) * ((neg_index_shift j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e' x j)) -
          x.basis_enum (z' x) 1 (a (z' x)) * ((neg_index_shift j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_power_eq_3 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_power_eq_3)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
