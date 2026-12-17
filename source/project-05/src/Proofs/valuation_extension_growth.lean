module
public import Proofs.jacobian_extension_existence
public import Proofs.schur_polynomial_transfer
import Proofs.mv_polynomial_l1_norm_2
import Proofs.valuation_ring_hom_properties_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (n := b + 2) (by omega) (b + 2))).trans (hG.2 b)

private theorem iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (monotone_growth_bound hG) k b

section Val
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

private theorem valuation_rational_extension [CharZero K] [CharZero F] :
    ∃ z' : bounded_height_framework.V.pointed_stalk_hom K F, (∀ a ∈ z.A, a ∈ z'.A ∧ z'.val a = z.val a) ∧
      ∀ q : ℚ, (q : K) ∈ z'.A := by
  let A' : Subring K :=
    { carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ (n : K) * y ∈ z.A}
      mul_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.mul_mem ha hb using 1
        push_cast
        ring
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.add_mem (z.A.mul_mem (natCast_mem z.A n') ha)
          (z.A.mul_mem (natCast_mem z.A n) hb) using 1
        push_cast
        ring
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, ha⟩
        exact ⟨n, hn, by simpa using z.A.neg_mem ha⟩ }
  have hcast : ∀ n : ℕ, n ≠ 0 → (n : F) ≠ 0 := fun n hn => Nat.cast_ne_zero.mpr hn
  have h_wd_eq : ∀ (y : K) (n n' : ℕ), n ≠ 0 → n' ≠ 0 → (n : K) * y ∈ z.A → (n' : K) * y ∈ z.A →
      z.val ((n : K) * y) / n = z.val ((n' : K) * y) / n' := by
    intro y n n' hn hn' h h'
    have e1 := z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (natCast_mem z.A n') h
    have e2 := z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (natCast_mem z.A n) h'
    rw [z.val_nat] at e1 e2
    have h_eval_pair : (n' : K) * ((n : K) * y) = (n : K) * ((n' : K) * y) := by ring
    rw [h_eval_pair, e2] at e1
    rw [div_eq_div_iff (hcast n hn) (hcast n' hn')]
    linear_combination -e1
  let ψ : A' → F := fun y =>
    z.val ((Classical.choose y.2 : ℕ) * (y : K)) / (Classical.choose y.2 : ℕ)
  have hψ : ∀ (y : A') (n : ℕ), n ≠ 0 → (n : K) * y ∈ z.A → ψ y = z.val ((n : K) * y) / n :=
    fun y n hn h => h_wd_eq _ _ _ (Classical.choose_spec y.2).1 hn (Classical.choose_spec y.2).2 h
  let φ' : A' →+* F :=
    { toFun := ψ
      map_one' := by
        rw [hψ 1 1 one_ne_zero (by simp)]
        simpa using z.val_nat 1
      map_mul' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hab : ((n * n' : ℕ) : K) * (a * b) = ((n : K) * a) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_mul, hab] using z.A.mul_mem ha hb), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_mul]
        rw [hab, z.valuation_preserves_multiplication_algebraic_independence_derivations_2 ha hb, Nat.cast_mul, mul_div_mul_comm]
      map_zero' := by
        rw [hψ 0 1 one_ne_zero (by simp)]
        simpa using z.val_nat 0
      map_add' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hA : (n' : K) * ((n : K) * a) ∈ z.A := z.A.mul_mem (natCast_mem z.A n') ha
        have hB : (n : K) * ((n' : K) * b) ∈ z.A := z.A.mul_mem (natCast_mem z.A n) hb
        have hab : ((n * n' : ℕ) : K) * (a + b) =
            (n' : K) * ((n : K) * a) + (n : K) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_add, hab] using z.A.add_mem hA hB), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_add]
        rw [hab, z.val_additive_on_A_height_and_valuation_bounds hA hB, z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (natCast_mem z.A n') ha,
          z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (natCast_mem z.A n) hb, z.val_nat, z.val_nat, Nat.cast_mul]
        field_simp [hcast n hn, hcast n' hn'] }
  have hmem : ∀ a ∈ z.A, a ∈ A' := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  refine ⟨⟨A', φ'⟩, fun a ha => ⟨hmem a ha, ?_⟩, fun q => ⟨q.den, q.den_ne_zero, ?_⟩⟩
  · rw [bounded_height_framework.V.pointed_stalk_hom.valuation_agrees_with_phi ⟨A', φ'⟩ (hmem a ha)]
    change ψ ⟨a, hmem a ha⟩ = _
    rw [hψ _ 1 one_ne_zero (by simpa using ha)]
    simp
  · have hq : (q.den : K) * (q : K) = q.num := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    rw [hq]
    exact intCast_mem z.A q.num

end Val

variable {G w' : ℕ → ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
  {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}

omit [CharZero F] in
theorem extension_structure.system_aeval_vanishing (S : extension_structure G w' T₀ ρ₀ x m₀) (hG : good_function_structure_probabilistic_independence_bounds G) (j : ℕ)
    (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : size_bound_class.polynomial_restriction_existence G) (h_jacobian_val_bounds : size_bound_class.coordinate_complexity_bound G) (hgen : Field.jacobian_determinant_nonvanishing)
    (hcard : Fintype.card ι ≤ m₀)
    (h : MvPolynomial ι ℤ) (hh : bounded_height_number_field_structure (G^[j + 1] S.m) h) (hx : aeval x h = 0) :
    aeval S.w h = 0 := by
  by_contra kernel_nonzero
  have hm : S.m ≤ G^[j + 1] S.m := iterate_growth_lower_bound_field_extension_transfer hG _ _
  have exists_orthogonal_nilpotent_element : ¬ bounded_algebraic_dependence (G (max (G^[j + 1] S.m) (G (G^[j + 1] S.m)))) fun t : S.T => x t := by
    intro hE
    apply S.not_bounded_dependence
    refine bounded_algebraic_dependence.mono ?_ hE
    rw [max_eq_right (monotone_growth_bound hG _)]
    simpa only [Function.iterate_succ_apply'] using hw'
  exact schur_polynomial_nonvanishing_transfer hnorm h_jacobian_val_bounds hgen S.etale
    (fun i hi => bounded_height_number_field_structure.mono hm (S.bounded i hi)) (hcard.trans (S.main_hypothesis_basic_bounds.trans hm)) S.w S.spec
    S.rel S.indep exists_orthogonal_nilpotent_element h hh kernel_nonzero hx

theorem extension_structure.chart_hom_existence (S : extension_structure G w' T₀ ρ₀ x m₀) (hG : good_function_structure_probabilistic_independence_bounds G) (j : ℕ)
    (hj : 1 ≤ j) (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : size_bound_class.polynomial_restriction_existence G) (h_jacobian_val_bounds : size_bound_class.coordinate_complexity_bound G) (hgen : Field.jacobian_determinant_nonvanishing)
    (h_point_eq : Field.field_nonvanishing_polynomial G) (hcard : Fintype.card ι ≤ m₀) (𝒢 : Finset S.K)
    (h𝒢 : Field.bounded_family_operations (G^[j] S.m) (fun t : S.T => S.w t) 𝒢) :
    ∃ φ : bounded_height_framework.V.pointed_stalk_hom S.K F, (∀ f ∈ 𝒢, f ∈ φ.A) ∧ (∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i) ∧
      ∀ q : ℚ, (q : S.K) ∈ φ.A := by
  let E : alg_indep_data_algebraic_independence_bounding := { K := S.K, τ := {t // t ∈ S.T}, y := fun t => S.w t, indep := S.indep }
  have h_eval_split : G S.m ≤ G^[j] S.m := by
    simpa using Monotone.monotone_iterate_of_le_map hG.1 (monotone_growth_bound hG S.m) hj
  have hι : Fintype.card ι ≤ G^[j] S.m := hcard.trans (S.main_hypothesis_basic_bounds.trans (iterate_growth_lower_bound_field_extension_transfer hG _ _))
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G^[j] S.m) S.w :=
    ⟨(Fintype.card_subtype_le _).trans hι, hι, fun l => bounded_dependence_with_constant.mono h_eval_split (S.size l)⟩
  obtain ⟨H, h_second_component_16, split_factor, existence_special_eigenvector⟩ := h_point_eq E (G^[j] S.m) ι S.w 𝒢 weighted_monomial_function S.gen_eq_top_2 h𝒢
  have h_bounded_height_struct_2 : bounded_height_number_field_structure (G^[j + 1] S.m) H := by rwa [Function.iterate_succ_apply']
  have h_remaining_13 : aeval x H ≠ 0 := fun hx =>
    split_factor (S.system_aeval_vanishing hG j hw' hnorm h_jacobian_val_bounds hgen hcard H h_bounded_height_struct_2 hx)
  obtain ⟨z, h_z_mem, hzw⟩ := existence_special_eigenvector F x S.spec h_remaining_13
  obtain ⟨z', hz', hq⟩ := valuation_rational_extension z
  exact ⟨z', fun f hf => (hz' f (h_z_mem f hf)).1,
    fun i => ⟨(hz' _ (hzw i).1).1, (hz' _ (hzw i).1).2.trans (hzw i).2⟩, hq⟩

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
