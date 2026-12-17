import Proofs.irreducibility_framework
import Proofs.graded_system_determinant
import Proofs.uniform_holding_lifting
import Proofs.valuation_axiom_system

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext
namespace ideal_saturation_main_theorems.weighted_derivative_properties
section
variable {N : ℕ} {A k : Type} [CommRing A] [Field k] (φ : A →+* k) (x w : Fin N → k)

def adjugate_times_eval (f : exponential_map_posdef N A) : k := ∑ i, eval₂ φ x (pderiv i f) * w i
theorem det_divisible_add (f g : exponential_map_posdef N A) : adjugate_times_eval φ x w (f + g) = adjugate_times_eval φ x w f + adjugate_times_eval φ x w g := by
  simp only [adjugate_times_eval, map_add, eval₂_add, add_mul, Finset.sum_add_distrib]
theorem weighted_derivative_finite_sum {ι : Type} (s : Finset ι) (f : ι → exponential_map_posdef N A) : adjugate_times_eval φ x w (∑ i ∈ s, f i) = ∑ i ∈ s, adjugate_times_eval φ x w (f i) := by
  simp only [adjugate_times_eval, map_sum, eval₂_sum, Finset.sum_mul]
  exact Finset.sum_comm
theorem p_adic_val_times_p_pow_m (f g : exponential_map_posdef N A) : adjugate_times_eval φ x w (f * g) = eval₂ φ x f * adjugate_times_eval φ x w g + eval₂ φ x g * adjugate_times_eval φ x w f := by
  simp only [adjugate_times_eval, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem weighted_derivative_of_variable (b : Fin N) : adjugate_times_eval φ x w (X b) = w b := by simp [adjugate_times_eval, pderiv_X, Pi.single_apply, apply_ite (eval₂ φ x)]
theorem det_divisible_sub (c : k) {f : exponential_map_posdef N A} {d : ℕ} (h : f.IsHomogeneous d) : adjugate_times_eval φ x (w - c • x) f = adjugate_times_eval φ x w f - c * (d * eval₂ φ x f) := by
  have e : adjugate_times_eval φ x x f = d * eval₂ φ x f := by simpa [adjugate_times_eval, mul_comm] using congrArg (eval₂Hom φ x) h.sum_X_mul_pderiv
  rw [← e]
  simp only [adjugate_times_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm c]
theorem weighted_derivative_commutes_with_ring_map {B : Type} [CommRing B] (ψ : B →+* A) (f : exponential_map_posdef N B) : adjugate_times_eval φ x w (map ψ f) = adjugate_times_eval (φ.comp ψ) x w f := by
  simp only [adjugate_times_eval, pderiv_map, eval₂_map]
theorem weighted_derivative_substitution (cr : cramer_rule_determinant) {c : ℕ} (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (j : Fin N) (f : exponential_map_posdef N A) :
    adjugate_times_eval φ x (fun i => eval₂ φ x (extended_jacobian_entry G κ j (X i))) f = eval₂ φ x (extended_jacobian_entry G κ j f) := by
  rw [(cr N _ A G κ j).1 f, eval₂_sum]
  simp only [adjugate_times_eval, eval₂_mul]
theorem polynomial_hom_add_variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (exponential_map_posdef N A)} {t : ℕ} (h : ∀ a b, (M a b).IsHomogeneous t) :
    M.det.IsHomogeneous (Fintype.card ι * t) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun s _ => zsmul_mem (K := homogeneousSubmodule (Fin N) A _) ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => M (s i) i) (fun _ => t) fun i _ => h _ _
theorem term_mul {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {c c' : k} {M M' : ι → Fin N → k} {V : J → Fin N → k}
    (h : ∀ μ : ι → J, c' * (Matrix.of fun a b => ∑ m, M' b m * V (μ a) m).det = c * (Matrix.of fun a b => ∑ m, M b m * V (μ a) m).det)
    {w : ι → Fin N → k} (hw : ∀ a, w a ∈ Submodule.span k (Set.range V)) :
    c' * (Matrix.of fun a b => ∑ m, M' b m * w a m).det = c * (Matrix.of fun a b => ∑ m, M b m * w a m).det := by
  choose t ht using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (hw a)
  obtain rfl : (fun a => ∑ j, t a j • V j) = w := funext ht
  have e : ∀ M : ι → Fin N → k, (Matrix.of fun a b => ∑ m, M b m * (∑ j, t a j • V j) m).det =
      ∑ μ : ι → J, (∏ a, t a (μ a)) • (Matrix.of fun a b => ∑ m, M b m * V (μ a) m).det := fun M =>
    let F := (Matrix.detRowAlternating (R := k) (n := ι)).toMultilinearMap.compLinearMap fun _ => (Matrix.of M).mulVecLin
    (F.map_sum fun a j => t a j • V j).trans (Finset.sum_congr rfl fun μ _ => F.map_smul_univ (fun a => t a (μ a)) fun a => V (μ a))
  rw [e, e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [mul_smul_comm, mul_smul_comm, h]
end

section
variable {σ : monomial_kind} {A k J J' : Type} [CommRing A] [Field k] (P : algebraic_patch_data σ A) (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
theorem equals_scaled (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : P.eval_2 φ β x w = eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
    (Matrix.of fun a b : Fin σ.r × Fin σ.n => (eval₂ φ x (P.h β) ^ 2)⁻¹ * (eval₂ φ x (P.h β) * adjugate_times_eval φ x (w a) (P.ψ β b.1 (σ.S β b.1 b.2)) -
      eval₂ φ x (P.ψ β b.1 (σ.S β b.1 b.2)) * adjugate_times_eval φ x (w a) (P.h β))).det := by
  refine congrArg (fun M : Matrix _ _ k => _ * M.det) (Matrix.ext fun a b => ?_)
  simp only [Matrix.of_apply, adjugate_times_eval, eval₂_sub, eval₂_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem eval_compose_ring_hom_id_eq_eval {B : Type} [CommRing B] (Q : algebraic_patch_data σ B) (ψ : B →+* A) : (Q.span_2 ψ).scaled_y0 φ β x = Q.scaled_y0 (φ.comp ψ) β x := by
  funext i j
  simp only [algebraic_patch_data.scaled_y0, algebraic_patch_data.span_2, eval₂_map]
theorem comp_gen_ring_hom_compatibility_3 {B : Type} [CommRing B] (Q : algebraic_patch_data σ B) (ψ : B →+* A) (w) : (Q.span_2 ψ).eval_2 φ β x w = Q.eval_2 (φ.comp ψ) β x w := by
  simp only [equals_scaled, algebraic_patch_data.span_2, eval₂_map, weighted_derivative_commutes_with_ring_map]
variable {c : ℕ} (G : Fin c → exponential_map_posdef σ.N' A) (κ : Fin c → Fin σ.N') (μ : Fin σ.r × Fin σ.n → Fin σ.N')
def le_of_le_default : exponential_map_posdef σ.N' A := P.u β * (Matrix.of fun a b : Fin σ.r × Fin σ.n => P.h β * extended_jacobian_entry G κ (μ a) (P.ψ β b.1 (σ.S β b.1 b.2)) -
  P.ψ β b.1 (σ.S β b.1 b.2) * extended_jacobian_entry G κ (μ a) (P.h β)).det
theorem via_cramer_numerator (cr : cramer_rule_determinant) : (P.eval_2 φ β x fun a i => eval₂ φ x (extended_jacobian_entry G κ (μ a) (X i))) =
    eval₂ φ x (le_of_le_default P β G κ μ) / eval₂ φ x (P.h β ^ (1 + 2 * Fintype.card (Fin σ.r × Fin σ.n))) := by
  have e : ∀ (M : Matrix (Fin σ.r × Fin σ.n) _ (exponential_map_posdef σ.N' A)) (t : k), (t • M.map (eval₂ φ x)).det = t ^ Fintype.card (Fin σ.r × Fin σ.n) * eval₂ φ x M.det :=
    fun M t => (Matrix.det_smul _ _).trans (congrArg _ (RingHom.map_det (eval₂Hom φ x) M).symm)
  rw [equals_scaled, le_of_le_default, eval₂_mul, eval₂_pow, pow_add, pow_mul, pow_one, ← div_mul_div_comm, div_eq_inv_mul (eval₂ φ x (Matrix.det _)), ← inv_pow (_ ^ 2), ← e]
  refine congrArg (fun M : Matrix _ _ k => _ * M.det) (Matrix.ext fun a b => ?_)
  simp only [weighted_derivative_substitution φ x cr, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, eval₂_sub, eval₂_mul, smul_eq_mul, inv_pow]
theorem cramer_numerator_homogeneous (cr : cramer_rule_determinant) {d : ℕ} (hG : ∀ i, (G i).IsHomogeneous d) (h : (P.h β).IsHomogeneous σ.e) (u : (P.u β).IsHomogeneous σ.e)
    (s : ∀ i j, (P.ψ β i j).IsHomogeneous σ.e) :
    (le_of_le_default P β G κ μ).IsHomogeneous (σ.e + Fintype.card (Fin σ.r × Fin σ.n) * (σ.e + (σ.e - 1 + c * (d - 1)))) := by
  have e : ∀ j {f : exponential_map_posdef σ.N' A}, f.IsHomogeneous σ.e → (extended_jacobian_entry G κ j f).IsHomogeneous (σ.e - 1 + c * (d - 1)) := fun j f t => by
    rw [(cr _ _ A G κ j).1 f]
    exact IsHomogeneous.sum _ _ _ fun i _ => t.pderiv.mul ((cr _ _ A G κ j).2.2.2.1 d hG i)
  exact u.mul (polynomial_hom_add_variable fun a b => (h.mul (e _ (s _ _))).sub ((s _ _).mul (e _ h)))

theorem index_type_constructor (o : auxiliary_data_spectral_sl2_analytic) [Fintype J] [Fintype J'] {G : J → exponential_map_posdef σ.N A} {G' : J' → exponential_map_posdef σ.N' A} {y : Fin σ.r → Fin σ.N → k} {d : ℕ}
    (fg_implies_finite_span : homogeneous_effective_property (σ.r * σ.n) σ.d' 0 0 G') (hG : ∀ j, (G j).IsHomogeneous d) (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
      ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (val_compatibility : ∀ (K : Type) [Field K] (ψ : A →+* K) z, is_pull_family (gen G') ψ z → ∃ β, eval₂ ψ z (P.h β) ≠ 0) (on : is_pull_family (gen G') φ x)
    (V : ∀ (f : exponential_map_posdef σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, is_pull_family (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, eval₂ φ x (P.h β) ≠ 0 ∧ ∀ i, P.scaled_y0 φ β x i = (y i (σ.l β i))⁻¹ • y i) (hy : ∀ i j, eval₂ φ (y i) (G j) = 0)
    (product_at_index_definition : ∀ w : Fin σ.r × Fin σ.n → _, (∀ a j, adjugate_times_eval φ x (w a) (G' j) = 0) → ∃ t, ∀ β, P.eval_2 φ β x w = t) : patching_condition G G' P := by
  have cr := o.cramer
  have one : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i, eval₂ ψ z (P.h β) ≠ 0 → P.scaled_y0 ψ β z i (σ.l β i) = 1 := fun ψ z β i h => by
    rw [algebraic_patch_data.scaled_y0, ((hom β).2.2 i).1, div_self h]
  have ev : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i j, eval₂ ψ z (P.h β) ≠ 0 →
      eval₂ ψ z (aeval (P.ψ β i) (G j)) = eval₂ ψ z (P.h β) ^ d * eval₂ ψ (P.scaled_y0 ψ β z i) (G j) := fun ψ z β i j h => by
    rw [← spec_condition_a.gl_one_section_exists ψ _ _ (hG j)]
    refine (eval₂Hom_bind₁ ψ z (P.ψ β i) (G j)).trans (congrArg (eval₂ ψ · (G j)) (funext fun t => ?_))
    exact (mul_div_cancel₀ _ h).symm
  refine ⟨hom, fun K _ ψ z label_set => ⟨val_compatibility K ψ z label_set, fun β h => ⟨fun i => ((o.gen _ A J G).1 K ψ _).1.2
    ⟨fun e => one_ne_zero ((one ψ z β i h).symm.trans (congrFun e _)), fun j => ?_⟩, fun β' h' => ⟨fun i => ⟨P.scaled_y0 ψ β' z i (σ.l β i), funext fun j => ?_⟩,
      fun w hw => ?_⟩⟩⟩⟩
  · refine (mul_eq_zero.1 ((ev ψ z β i j h).symm.trans (V _ _ ((hG j).aeval _ ((hom β).2.2 i).2) ?_ K ψ z label_set))).resolve_left (pow_ne_zero _ h)
    rw [ev φ x β i j (val β).1, (val β).2, spec_condition_a.gl_one_section_exists φ _ _ (hG j), hy, mul_zero, mul_zero]
  · have e : ∀ {K : Type} [Field K] (ψ : A →+* K) z, eval₂ ψ z (P.h β) ≠ 0 → eval₂ ψ z (P.h β') ≠ 0 →
        (eval₂ ψ z (P.ψ β' i j * P.h β - P.ψ β' i (σ.l β i) * P.ψ β i j) = 0 ↔ P.scaled_y0 ψ β' z i j = P.scaled_y0 ψ β' z i (σ.l β i) * P.scaled_y0 ψ β z i j) :=
      fun ψ z a b => by
        rw [eval₂_sub, eval₂_mul, eval₂_mul, sub_eq_zero, algebraic_patch_data.scaled_y0, algebraic_patch_data.scaled_y0, algebraic_patch_data.scaled_y0, div_mul_eq_mul_div, div_left_inj' b, ← mul_div_assoc,
          eq_div_iff a]
    refine (e ψ z h h').1 (V _ _ (((((hom β').2.2 i).2 j).mul (hom β).1).sub ((((hom β').2.2 i).2 _).mul (((hom β).2.2 i).2 j)))
      ((e φ x (val β).1 (val β').1).2 ?_) K ψ z label_set)
    have t := one φ x β i (val β).1
    simp only [(val _).2, Pi.smul_apply, smul_eq_mul] at t ⊢
    linear_combination -((y i (σ.l β' i))⁻¹ * y i j) * t
  · obtain ⟨ι, κ, g, -, h4⟩ := fg_implies_finite_span.2.1 K ψ z label_set
    rw [eval₂_mul, mul_ne_zero_iff] at h4
    obtain ⟨μ₀, -, h_sub_ne_zero, -⟩ := differentiability_determinant.extend_derivations_to_adjoin (Matrix.of fun r s => eval₂ ψ z (pderiv s (G' (ι r)))) κ
      (fun h0 => h4.2 ((RingHom.map_det (eval₂Hom ψ z) _).trans h0)) rfl (fun j s => eval₂ ψ z (extended_jacobian_entry (G' ∘ ι) κ j (X s))) _ h4.2
      (fun j => funext fun r => (weighted_derivative_substitution ψ z cr (G' ∘ ι) κ j (G' (ι r))).trans
        ((congrArg (eval₂ ψ z) ((cr _ _ A (G' ∘ ι) κ j).2.1 r)).trans (eval₂_zero _ _)))
      fun j i hi => by
        rw [(cr _ _ A (G' ∘ ι) κ j).2.2.1 i hi]
        split_ifs
        exacts [rfl, eval₂_zero _ _]
    refine term_mul (fun μ => ?_) fun a => (h_sub_ne_zero (w a)).2 (funext fun r => hw a _ (Ideal.subset_span ⟨ι r, rfl⟩))
    obtain ⟨_, _, can⟩ := fg_implies_finite_span.2.2
    obtain ⟨v, _, v1, v2, -⟩ := can.2 k φ x on.1 on.2
    obtain ⟨t, ht⟩ := product_at_index_definition (fun a i => eval₂ φ x (extended_jacobian_entry (G' ∘ ι) κ ((μ₀ ∘ μ) a) (X i))) fun a j => (weighted_derivative_substitution φ x cr _ κ _ _).trans
      (Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl)))
        (((((o.gen _ A J' G').1 k φ x).2 on).2 _ v ⟨v1, v2⟩).2.2 (Fin.cons j ι) (Fin.cons (μ₀ (μ a)) κ)))
    have e := (ht β').trans (ht β).symm
    have lie_subalgebra_construction := fun β => cramer_numerator_homogeneous P β (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => fg_implies_finite_span.1 _) (hom β).1 (hom β).2.1 fun i => ((hom β).2.2 i).2
    refine (via_cramer_numerator P ψ β' z (G' ∘ ι) κ (μ₀ ∘ μ) cr).trans (Eq.trans ?_ (via_cramer_numerator P ψ β z (G' ∘ ι) κ (μ₀ ∘ μ) cr).symm)
    rw [via_cramer_numerator P φ β' x _ _ _ cr, via_cramer_numerator P φ β x _ _ _ cr, div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ (val β').1)
      (by rw [eval₂_pow]; exact pow_ne_zero _ (val β).1), ← eval₂_mul, ← eval₂_mul, ← sub_eq_zero, ← eval₂_sub] at e
    rw [div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ h') (by rw [eval₂_pow]; exact pow_ne_zero _ h), ← eval₂_mul, ← eval₂_mul,
      ← sub_eq_zero, ← eval₂_sub]
    exact V _ _ (((lie_subalgebra_construction β').mul ((hom β).1.pow _)).sub ((lie_subalgebra_construction β).mul ((hom β').1.pow _))) e K ψ z label_set
end

variable {N : ℕ} {k E L J : Type} [Field k] [Field E] [Field L] [Algebra E L] {G : J → exponential_map_posdef N E} {z w : Fin N → L}
theorem parametrized_family_existence (D : Derivation E L L) (h : ∀ i, D (z i) = w i) (f : exponential_map_posdef N E) : D (eval₂ (algebraMap E L) z f) = adjugate_times_eval (algebraMap E L) z w f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [adjugate_times_eval]
  | add p q a b => rw [eval₂_add, map_add, det_divisible_add, a, b]
  | mul_X p i a => rw [eval₂_mul, p_adic_val_times_p_pow_m, weighted_derivative_of_variable, D.leibniz, a, eval₂_X, h, smul_eq_mul, smul_eq_mul]
theorem gen_G_is_transcendence_basis (o : auxiliary_data_spectral_sl2_analytic) [Fintype J] {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (g : good_hypothesis G z) : is_pull_family (gen G) (algebraMap E L) z :=
  ((o.gen N E J G).1 L _ z).1.2 ⟨g.1, fun j => (g.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩⟩
theorem shift_deriv (o : auxiliary_data_spectral_sl2_analytic) [Fintype J] {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (g : good_hypothesis G z) {b : Fin N} (integral_root_selector : z b = 1) (bound_n_H : w b = 0)
    (top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤) (hw : ∀ j, adjugate_times_eval (algebraMap E L) z w (G j) = 0) :
    ∃ D : Derivation E L L, ∀ i, D (z i) = w i := by
  have on := gen_G_is_transcendence_basis o hG g
  refine o.derive N E L z w (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))) fun f hf => ?_
  · rintro _ ⟨i, j, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  have power_sum_product_bound : ∀ (m : ℕ) (u : exponential_map_posdef N E), adjugate_times_eval (algebraMap E L) z w (X b ^ m * u) = adjugate_times_eval (algebraMap E L) z w u := fun m u => by
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih => rw [pow_succ', mul_assoc, p_adic_val_times_p_pow_m, weighted_derivative_of_variable, eval₂_X, integral_root_selector, bound_n_H, ih, one_mul, mul_zero, add_zero]
  have s := (g.2 (∑ m ∈ Finset.range (f.totalDegree + 1), X b ^ (f.totalDegree - m) * homogeneousComponent m f) f.totalDegree
    (IsHomogeneous.sum _ _ _ fun m hm => by
      have := (isHomogeneous_X_pow b (f.totalDegree - m)).mul (homogeneousComponent_isHomogeneous m f)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))] at this)).2 (by
    simp only [map_sum, map_mul, map_pow, aeval_X, integral_root_selector, one_pow, one_mul]
    rw [← map_sum, sum_homogeneousComponent, hf])
  have t : adjugate_times_eval (algebraMap E L) z w _ = 0 := (((o.sat N E (gen G)).2.2.2.1 L _ z).2 on).ge (((((o.gen N E J G).1 L _ z).2 on).1 w).2 hw) _ s
  rw [weighted_derivative_finite_sum] at t
  simp only [power_sum_product_bound] at t
  rwa [← weighted_derivative_finite_sum, sum_homogeneousComponent] at t
theorem exp (o : auxiliary_data_spectral_sl2_analytic) [CharZero E] {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → L} (bounded_function_finset : IsTranscendenceBasis E x) (D : ι → Derivation E L L)
    (du : ∀ u v, D u (x v) = if u = v then 1 else 0) (D' : Derivation E L L) (y : L) : D' y = ∑ q, D' (x q) * D q y := by
  have s : ∀ y, (∑ q, D' (x q) • D q) y = ∑ q, D' (x q) * D q y := fun y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun q => D' (x q) • D q) Finset.univ) y).trans (Finset.sum_apply _ _ _)
  have := ((o.derivation_axioms_2 E L).1 (Set.range x) y).1 (bounded_function_finset.isAlgebraic_field.isAlgebraic y) (D' - ∑ q, D' (x q) • D q) (by
    rintro _ ⟨v, rfl⟩
    rw [Derivation.sub_apply, s]
    simp [du])
  rwa [Derivation.sub_apply, s, sub_eq_zero] at this
variable [Algebra k L]
def up (D : Derivation k L L) (h : ∀ c : E, D (algebraMap E L c) = 0) : Derivation E L L :=
  .mk' { toFun := D, map_add' := map_add D
         map_smul' := fun c y => by rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, RingHom.id_apply, Algebra.smul_def c, smul_eq_mul] } D.leibniz

variable {σ : monomial_kind} {a p b : ℕ} {G' : J → exponential_map_posdef σ.N' E} {P : algebraic_patch_data σ E} {γ : atom_collection σ.N σ.n a E} {l : Fin σ.N} {S : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} (h : auxiliary_solution_structure b G' P γ l S x D ω z)
include h
theorem norm : ∃ z c, z c = 1 ∧ auxiliary_solution_structure b G' P γ l S x D ω z := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h.build_monic_poly.1
  have c0 : (z c)⁻¹ ≠ 0 := inv_ne_zero hc
  have sc : ∀ {f : exponential_map_posdef σ.N' E} {d}, f.IsHomogeneous d → aeval ((z c)⁻¹ • z) f = (z c)⁻¹ ^ d * aeval z f := spec_condition_a.gl_one_section_exists (algebraMap E L) _ z
  have q : ∀ {f : exponential_map_posdef σ.N' E} β, f.IsHomogeneous σ.e → aeval ((z c)⁻¹ • z) f / aeval ((z c)⁻¹ • z) (P.h β) = aeval z f / aeval z (P.h β) := fun β t => by
    rw [sc t, sc (h.hom β).1, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
  refine ⟨(z c)⁻¹ • z, c, inv_mul_cancel₀ hc, h.fg_implies_finite_span, ⟨smul_ne_zero c0 h.build_monic_poly.1, fun f d t => ?_⟩, ?_, h.pos, h.hom, h.cover, fun β => ?_⟩
  · rw [sc t, mul_eq_zero_iff_left (pow_ne_zero _ c0)]
    exact h.build_monic_poly.2 f d t
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c0]
    exact h.top
  · rw [show P.scaled_y0 (algebraMap E L) β ((z c)⁻¹ • z) = P.scaled_y0 (algebraMap E L) β z from funext fun i => funext fun j => q β (((h.hom β).2.2 i).2 j),
      q β (h.hom β).2.1, sc (h.hom β).1]
    exact ⟨mul_ne_zero (pow_ne_zero _ c0) (h.val β).1, (h.val β).2⟩
theorem constancy (o : auxiliary_data_spectral_sl2_analytic) [CharZero E] [Fintype J] {c : Fin σ.N'} (zc : z c = 1) (bounded_function_finset : IsTranscendenceBasis E fun q : Fin σ.r × Fin σ.n => x q.1 (S q.2))
    (kill : ∀ u e, D (.inr u) (algebraMap E L e) = 0) (du : ∀ u v : Fin σ.r × Fin σ.n, D (.inr u) (x v.1 (S v.2)) = if u = v then 1 else 0)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → L) (hw : ∀ a j, adjugate_times_eval (algebraMap E L) z (w a) (G' j) = 0) :
    ∃ t, ∀ β, P.eval_2 (algebraMap E L) β z w = t := by
  choose D' hD using fun u => shift_deriv (w := w u - w u c • z) o h.fg_implies_finite_span.1 h.build_monic_poly zc (by simp [zc]) h.top fun j => by
    rw [det_divisible_sub _ _ _ _ (h.fg_implies_finite_span.1 j), hw, (gen_G_is_transcendence_basis o h.fg_implies_finite_span.1 h.build_monic_poly).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero, mul_zero, sub_zero]
  refine ⟨ω * (Matrix.of fun u v : Fin σ.r × Fin σ.n => D' u (x v.1 (S v.2))).det, fun β => ?_⟩
  rw [← (h.val β).2.2.1, mul_assoc, mul_comm (Matrix.det _), ← Matrix.det_mul, equals_scaled]
  refine congrArg (fun M : Matrix _ _ L => _ * M.det) (Matrix.ext fun u v => Eq.trans ?_ (exp o bounded_function_finset (fun u => up (D (.inr u)) (kill u)) du (D' u) _))
  rw [algebraic_patch_data.scaled_y0, Derivation.leibniz_div, parametrized_family_existence _ (hD u), parametrized_family_existence _ (hD u), det_divisible_sub _ _ _ _ (h.hom β).1, det_divisible_sub _ _ _ _ (((h.hom β).2.2 _).2 _)]
  simp only [Matrix.of_apply, smul_eq_mul]
  ring
end ideal_saturation_main_theorems.weighted_derivative_properties

namespace ideal_saturation_main_theorems
open weighted_derivative_properties in
theorem main_implication_ideal_saturation_main_theorems_5 : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → descent_with_homogeneity_and_generation := by
  intro o va k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω _ hb _ e1 _ hG _ modified_energy_functional N' d' q e' q' l S G' P z hp
  clear e1
  have := RingHom.charZero (algebraMap k ℂ)
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨z, c, zc, hp⟩ := weighted_derivative_properties.norm hp
  have product_at_index_definition := constancy hp o zc modified_energy_functional.basis (fun u t => by
    rw [((o.derivation_axioms_2 k L).2.2 E).2 p τ δ hb.basis hb.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((modified_energy_functional.dual (.inr u) (.inl i)).trans (if_neg Sum.inr_ne_inl)))
    fun u v => (modified_energy_functional.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  obtain ⟨T₁, f₁, h₁⟩ := o.prop_finite_descent _ _ _ _ _ E _ G' hp.fg_implies_finite_span
  obtain ⟨T₂, f₂, h₂⟩ := uniform_lifting_and_separation.nz (fun J _ F f h => (o.sat N' E (gen F)).2.2.2.2.1 f fun k _ φ x t => h k φ x (((o.gen _ E J F).1 k φ x).1.1 t))
    (F₀ := G') (H₀ := P.h) fun K _ φ w t => hp.cover K φ w (((o.gen _ E _ G').1 K φ w).1.2 t)
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A τ₁ y₁ G₁ galois_group_eq P₁ _ sub _ _ g1 g2 eta2_over_eta3_cubed => ?_⟩
  have i : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have s : T₁ ∪ T₂ ⊆ Set.range (A.val : A →+* E) := fun t m => ⟨⟨t, sub m⟩, rfl⟩
  generalize (A.val : A →+* E) = ι at i s g1 g2 eta2_over_eta3_cubed
  have fg_implies_finite_span := h₁ A ι galois_group_eq i (Set.subset_union_left.trans s) g2
  subst g1 g2 eta2_over_eta3_cubed
  have on := gen_G_is_transcendence_basis o hp.fg_implies_finite_span.1 hp.build_monic_poly
  refine ⟨fg_implies_finite_span, index_type_constructor P₁ ((algebraMap E L).comp ι) z o (y := x) fg_implies_finite_span (fun j => .of_map i (hG j)) (fun β => ⟨.of_map i (hp.hom β).1, .of_map i (hp.hom β).2.1,
    fun t => ⟨map_injective ι i ((hp.hom β).2.2 t).1, fun j => .of_map i (((hp.hom β).2.2 t).2 j)⟩⟩)
    (fun K _ ψ w t => h₂ A ι i (Set.subset_union_right.trans s) galois_group_eq P₁.h (fun _ => rfl) (fun _ => rfl) K ψ w (((o.gen _ A _ galois_group_eq).1 K ψ w).1.1 t))
    (((o.gen _ A _ galois_group_eq).1 L _ z).1.2 ⟨on.1, fun j => (eval₂_map ι z _ _).symm.trans (on.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩)
    (fun f t hf u => va _ _ A E _ ι galois_group_eq f i fg_implies_finite_span.2.1 ((hp.build_monic_poly.2 _ t (hf.map ι)).2 ((eval₂_map ι z _ f).trans u)))
    (fun β => ⟨(eval₂_map ι z _ _).symm.trans_ne (hp.val β).1, fun t => (congrFun (eval_compose_ring_hom_id_eq_eval _ β z P₁ ι) t).symm.trans ((hp.val β).2.1 t)⟩)
    (fun t j => (eval₂_map ι _ _ _).symm.trans ((modified_energy_functional.on t).1.2 _ (Ideal.subset_span ⟨j, rfl⟩))) fun w hw => ?_⟩
  exact (product_at_index_definition w fun u j => (weighted_derivative_commutes_with_ring_map _ z _ ι _).trans (hw u j)).imp fun t ht β => (comp_gen_ring_hom_compatibility_3 _ β z P₁ ι w).symm.trans (ht β)
end ideal_saturation_main_theorems
