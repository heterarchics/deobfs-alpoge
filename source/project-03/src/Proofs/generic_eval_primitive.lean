module
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace height_bounds_and_integral_closure

def gen_element_of_index_height_bounds_and_integral_closure (w : ι → E.K) (l : ι) : gen w := ⟨w l, IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)⟩

theorem aeval_gen_coe_eq_aeval (p : MvPolynomial ι ℤ) : ((aeval (gen_element_of_index_height_bounds_and_integral_closure w) p : gen w) : E.K) = aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, gen_element_of_index_height_bounds_and_integral_closure]

end height_bounds_and_integral_closure

open height_bounds_and_integral_closure

namespace auxiliary_polynomial_system_height_bound_transcendence
variable (M : auxiliary_polynomial_system_height_bound_transcendence g w)

def eval_basis : Fin M.dim → E.K := fun k => aeval w (M.base k)

def gen_eval_basis : Fin M.dim → gen w := fun k => aeval (gen_element_of_index_height_bounds_and_integral_closure w) (M.base k)

def eval_prim : E.K := aeval w M.prim

def gen_eval_prim : gen w := aeval (gen_element_of_index_height_bounds_and_integral_closure w) M.prim

theorem gen_eval_basis_coe_eq (k : Fin M.dim) : (M.gen_eval_basis k : E.K) = M.eval_basis k := aeval_gen_coe_eq_aeval _

theorem gen_eval_prim_coe_eq : (M.gen_eval_prim : E.K) = M.eval_prim := aeval_gen_coe_eq_aeval _

def indep_data : alg_indep_data_algebraic_independence_bounding where
  K := E.K
  τ := Fin M.dim
  y := M.eval_basis
  indep := M.indep

@[reducible] def alg_gen_w : Algebra (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (aeval M.gen_eval_basis).toRingHom.toAlgebra

attribute [local instance] alg_gen_w

theorem algebraMap_gen_coe_eq_aeval (a : MvPolynomial (Fin M.dim) ℚ) :
    ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) a : gen w) : E.K) = aeval M.eval_basis a := by
  show (gen w).val (aeval M.gen_eval_basis a) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f a) (funext fun k => M.gen_eval_basis_coe_eq k)

theorem algebraMap_gen_injective : Function.Injective (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)) := by
  intro a b h
  apply M.indep
  have := congrArg (fun x : gen w => (x : E.K)) h
  simp only [algebraMap_gen_coe_eq_aeval] at this
  exact this

instance faithful_smul_gen_w : FaithfulSMul (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr M.algebraMap_gen_injective

@[reducible] def alg_fraction_ring_gen_w : Algebra (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] alg_fraction_ring_gen_w

instance scalar_tower_fraction_ring : IsScalarTower (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (gen w) := FractionRing.isScalarTower_liftAlgebra _ _

theorem eval_mem_iff_zero (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    q.eval₂ (aeval (R := ℤ) M.base).toRingHom u ∈ kernel_eval_hom w ↔
      q.eval₂ (aeval (R := ℤ) M.eval_basis).toRingHom (aeval w u) = 0 := by
  rw [kernel_eval_hom, RingHom.mem_ker]
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.eval_basis).toRingHom := RingHom.ext fun p => by
    show aeval w (aeval M.base p) = aeval M.eval_basis p
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact Iff.of_eq (congrArg (· = 0) h2)

def aeval_alg_equiv : MvPolynomial (Fin M.dim) ℚ ≃ₐ[ℚ] adjoin_range_bounded_integral_presentation M.eval_basis := M.indep.aevalEquiv

theorem alg_equiv_coe_eq_aeval (a : MvPolynomial (Fin M.dim) ℚ) : (M.aeval_alg_equiv a : E.K) = aeval M.eval_basis a :=
  M.indep.algebraMap_aevalEquiv a

theorem span_range_eq_image_of_span {m : ℕ} (z : Fin m → gen w) :
    (Submodule.span (adjoin_range_bounded_integral_presentation M.eval_basis) (Set.range fun i => (z i : E.K)) : Set E.K) =
      Subtype.val '' (Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) : Set (gen w)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun i => M.aeval_alg_equiv.symm (c i), rfl⟩, ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, algebraMap_gen_coe_eq_aeval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← alg_equiv_coe_eq_aeval, AlgEquiv.apply_symm_apply]
    rfl
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => M.aeval_alg_equiv (c i), ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, algebraMap_gen_coe_eq_aeval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← alg_equiv_coe_eq_aeval]
    rfl

theorem commutes_with_image {J : Set (gen w)} {d : gen w} (hd : d ∈ J) (hd₀ : d ≠ 0) :
    coeff_submodule (Subtype.val '' J) = Subtype.val '' coeff_submodule J := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hdu⟩ := hy (d : E.K) ⟨d, hd, rfl⟩
    have hd' : (d : E.K) ≠ 0 := fun h => hd₀ (Subtype.val_injective (by simpa using h))
    have h_y_le_u_sq : y = ((u / d : gen w) : E.K) := by
      rw [IntermediateField.coe_div, hdu, mul_div_cancel_right₀ _ hd']
    refine ⟨u / d, fun x hx => ?_, h_y_le_u_sq.symm⟩
    obtain ⟨v, boolean_component_weight, hvx⟩ := hy (x : E.K) ⟨x, hx, rfl⟩
    have : v = u / d * x := Subtype.val_injective (by rw [hvx, IntermediateField.coe_mul, ← h_y_le_u_sq])
    exact this ▸ boolean_component_weight
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨y * x, hy x hx, rfl⟩

theorem integral_closure_image_eq (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w))
    (D : MvPolynomial (Fin M.dim) ℤ) (hD : D ≠ 0) :
    coeff_submodule {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.eval_basis D * y} =
    Subtype.val '' coeff_submodule (divisor_set O (map (algebraMap ℤ ℚ) D)) := by
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ y : gen w, ((map (algebraMap ℤ ℚ) D • y : gen w) : E.K) = aeval (R := ℤ) M.eval_basis D * y := fun y => by
    rw [Algebra.smul_def, IntermediateField.coe_mul, algebraMap_gen_coe_eq_aeval, aeval_map_algebraMap]
  have left_kernel_of_one_minus_eps : {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.eval_basis D * y} =
      Subtype.val '' divisor_set O (map (algebraMap ℤ ℚ) D) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n, _, ⟨y, hy, rfl⟩, h⟩
      exact ⟨x, ⟨hx, n, y, hy, Subtype.val_injective (by rw [IntermediateField.coe_pow, aeval_scaling_homogeneous_norm_and_integral_dependence]; exact h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, n, y, hy, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, n, y, ⟨y, hy, rfl⟩, by rw [← IntermediateField.coe_pow, h, aeval_scaling_homogeneous_norm_and_integral_dependence]⟩
  rw [left_kernel_of_one_minus_eps]
  refine commutes_with_image (d := map (algebraMap ℤ ℚ) D • 1) ⟨?_, 1, 1, O.one_mem, by rw [pow_one]⟩ ?_
  · exact Subalgebra.smul_mem _ O.one_mem _
  · intro h
    have := congrArg (fun x : gen w => (x : E.K)) h
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, IntermediateField.coe_one, mul_one, IntermediateField.coe_zero] at this
    exact hD (by
      have h0 : aeval M.eval_basis (map (algebraMap ℤ ℚ) D) = aeval M.eval_basis (0 : MvPolynomial (Fin M.dim) ℚ) := by
        rw [aeval_map_algebraMap, this, map_zero]
      exact (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int) (by simpa using M.indep h0))

theorem isIntegral_coe_2 {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) (x : E.K) := by
  refine IsIntegral.map_of_comp_eq M.aeval_alg_equiv.toRingHom (gen w).val.toRingHom (RingHom.ext fun a => ?_) hx
  show ((M.aeval_alg_equiv a : adjoin_range_bounded_integral_presentation M.eval_basis) : E.K) = ((algebraMap _ (gen w) a : gen w) : E.K)
  rw [alg_equiv_coe_eq_aeval, algebraMap_gen_coe_eq_aeval]

theorem isIntegral_of_coe {x : gen w} (hx : IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) (x : E.K)) :
    IsIntegral (MvPolynomial (Fin M.dim) ℚ) x := by
  obtain ⟨p, hp, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hx
  refine ⟨p.map M.aeval_alg_equiv.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    M.aeval_alg_equiv.symm.toRingHom) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      M.aeval_alg_equiv.symm.toRingHom) = algebraMap (adjoin_range_bounded_integral_presentation M.eval_basis) E.K := RingHom.ext fun c => by
    show ((algebraMap _ (gen w) (M.aeval_alg_equiv.symm c) : gen w) : E.K) = (c : E.K)
    rw [algebraMap_gen_coe_eq_aeval, ← alg_equiv_coe_eq_aeval, AlgEquiv.apply_symm_apply]
  rw [hc] at h
  exact h.trans homogeneous_form_eval_diophantine_approximation_main_2

end auxiliary_polynomial_system_height_bound_transcendence
end bounded_height_framework.bounded_integral_presentation
