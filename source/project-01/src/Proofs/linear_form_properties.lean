import Proofs.ideal_saturation_main_2
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

noncomputable section
namespace ideal_saturation_main_theorems.F.linear_forms_and_integrality_conditions
open MvPolynomial
open Matrix hiding map
variable {N : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B]
def linear_map_preserves_reduction (a : Fin N → A) : exponential_map_posdef N A := ∑ j, C (a j) * X j
theorem identity_matrix_row_is_single (i : Fin N) : (1 : Matrix (Fin N) (Fin N) A) i = Pi.single i 1 := _root_.funext fun j => by rw [one_apply, Pi.single_apply, if_congr eq_comm rfl rfl]
theorem linear_form_is_homogeneous_one_hilbert_function_linear_forms (a : Fin N → A) : (linear_map_preserves_reduction a).IsHomogeneous 1 := .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
theorem linear_form_additive (a b : Fin N → A) : linear_map_preserves_reduction (a + b) = linear_map_preserves_reduction a + linear_map_preserves_reduction b := by simp [linear_map_preserves_reduction, add_mul, Finset.sum_add_distrib]
theorem eval_finsupp_smul (c : A) (a : Fin N → A) : linear_map_preserves_reduction (c • a) = C c * linear_map_preserves_reduction a := by simp [linear_map_preserves_reduction, Finset.mul_sum, mul_assoc]
theorem linear_form_single_is_X (l : Fin N) : linear_map_preserves_reduction (Pi.single l (1 : A)) = X l := by simp [linear_map_preserves_reduction, Pi.single_apply, apply_ite C]
theorem linear_form_commutes_with_map (φ : A →+* B) (a : Fin N → A) : map φ (linear_map_preserves_reduction a) = linear_map_preserves_reduction fun i => φ (a i) := by simp [linear_map_preserves_reduction]
theorem eval_single_at_linear_form (a : Fin N → A) (i : Fin N) : eval (Pi.single i 1) (linear_map_preserves_reduction a) = a i := by simp [linear_map_preserves_reduction, Pi.single_apply]
theorem aeval_matrix_mul_vecMul (H : Matrix (Fin N) (Fin N) A) (a : Fin N → A) : aeval (fun i => linear_map_preserves_reduction (H i)) (linear_map_preserves_reduction a) = linear_map_preserves_reduction (a ᵥ* H) := by
  simp only [linear_map_preserves_reduction, map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem homogeneous_component_mul_of_homogeneous {a : exponential_map_posdef N A} {e : ℕ} (h : a.IsHomogeneous e) (m : ℕ) (f : exponential_map_posdef N A) : homogeneousComponent (e + m) (a * f) = a * homogeneousComponent m f := by
  induction f using induction_on' with
  | monomial d c =>
    rw [homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial c rfl)), homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [add_right_inj, mul_ite, mul_zero]
  | add p q u v => rw [mul_add, map_add, map_add, mul_add, u, v]
theorem map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (φ : A →+* B) (m : ℕ) (f : exponential_map_posdef N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := MvPolynomial.ext _ _ fun d => by
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite φ, map_zero]
theorem homogeneous_component_id {f : exponential_map_posdef N A} {m : ℕ} (h : f.IsHomogeneous m) : homogeneousComponent m f = f := (homogeneousComponent_of_mem h).trans (if_pos rfl)
theorem lift_2 (g : GL (Fin N) A) {I : Ideal (exponential_map_posdef N A)} {f : exponential_map_posdef N A} (h : f ∈ move g I) : aeval (fun i => linear_map_preserves_reduction ((g⁻¹).val i)) f ∈ I := by
  rw [move] at h
  refine Ideal.mem_comap.1 ((Ideal.span_le (I := I.comap (aeval fun i => linear_map_preserves_reduction ((g⁻¹).val i) : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A))).2 ?_ h)
  rintro _ ⟨p, m, rfl⟩
  have e : (aeval fun i => linear_map_preserves_reduction ((g⁻¹).val i) : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A).comp (aeval fun i => linear_map_preserves_reduction (g.val i)) = AlgHom.id A _ := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, aeval_matrix_mul_vecMul, show g.val i ᵥ* (g⁻¹).val = Pi.single i 1 from (congrFun g.mul_inv i).trans (identity_matrix_row_is_single i), linear_form_single_is_X, AlgHom.id_apply]
  have e2 := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply, AlgHom.id_apply] at e2
  rw [SetLike.mem_coe, Ideal.mem_comap, show derivation_frame_existence.subst g.val p = aeval (fun i => linear_map_preserves_reduction (g.val i)) p by simp only [derivation_frame_existence.subst, linear_map_preserves_reduction], e2]
  exact m
end

variable {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (exponential_map_posdef N K))
def good_ring (m : ℕ) (F : exponential_map_posdef N K) : Prop := ∀ l, ∃ (e : ℕ) (f : exponential_map_posdef N O), f.IsHomogeneous (e + m) ∧ X l ^ e * F - map O.subtype f ∈ I
variable {O I}
theorem good_ring.of_le_pow_two {m : ℕ} {f : exponential_map_posdef N O} (h : f.IsHomogeneous m) : good_ring O I m (map O.subtype f) := fun _ => ⟨0, f, by rwa [zero_add], by simp⟩
theorem good_ring.add {m : ℕ} {F G : exponential_map_posdef N K} (a : good_ring O I m F) (b : good_ring O I m G) : good_ring O I m (F + G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', X l ^ e' * f + X l ^ e * f', .add (by convert (isHomogeneous_X_pow l e').mul p using 1; ring) (by convert (isHomogeneous_X_pow l e).mul p' using 1; ring), ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e') q) (I.mul_mem_left (X l ^ e) q') using 1
  simp only [map_add, map_mul, map_pow, map_X]
  ring
theorem good_ring.mul {m m' : ℕ} {F G : exponential_map_posdef N K} (a : good_ring O I m F) (b : good_ring O I m' G) : good_ring O I (m + m') (F * G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', f * f', by convert p.mul p' using 1; ring, ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e' * G) q) (I.mul_mem_left (map O.subtype f) q') using 1
  rw [map_mul]
  ring
theorem good_ring.C (c : O) : good_ring O I 0 (C c.1) := (map_C O.subtype c : map O.subtype (MvPolynomial.C c : exponential_map_posdef N O) = _) ▸ good_ring.of_le_pow_two (isHomogeneous_C _ c)
theorem good_ring.zero_2 (m : ℕ) : good_ring O I m 0 := by simpa using good_ring.of_le_pow_two (I := I) (isHomogeneous_zero (Fin N) O m)
theorem good_ring.comp {y : Fin N → exponential_map_posdef N K} (h : ∀ i, (y i).IsHomogeneous 1 ∧ good_ring O I 1 (y i)) (m : ℕ) (f : exponential_map_posdef N O) : good_ring O I m (homogeneousComponent m (aeval y (map O.subtype f))) := by
  let S : Submonoid (exponential_map_posdef N K) := ⟨⟨{F | ∃ m, F.IsHomogeneous m ∧ good_ring O I m F}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, b.mul d⟩⟩, 0, isHomogeneous_one _ _, good_ring.C 1⟩
  induction f using induction_on' with
  | monomial d c =>
    obtain ⟨k, a, b⟩ : aeval y (map O.subtype (monomial d c)) ∈ S := by
      rw [map_monomial, aeval_monomial]
      exact S.mul_mem ⟨0, isHomogeneous_C _ _, good_ring.C c⟩ (S.prod_mem fun i _ => S.pow_mem ⟨1, h i⟩ _)
    rw [homogeneousComponent_of_mem a]
    split_ifs with z
    exacts [z ▸ b, .zero_2 m]
  | add p q u v => rw [map_add, map_add, map_add]; exact u.add v

theorem index_var {π : O} (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {f : exponential_map_posdef N O} (h : f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π}) (m : ℕ) :
    ∃ j c, map O.subtype j ∈ I ∧ j.IsHomogeneous m ∧ homogeneousComponent m f = j + C π * c := by
  obtain ⟨j, a, _, b, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 b
  exact ⟨_, _, by rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]; exact hom _ a m, homogeneousComponent_isHomogeneous m j, by rw [map_add, homogeneousComponent_C_mul]⟩

theorem bound [IsDiscreteValuationRing O] {π : O} (pi : Irreducible π) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (coordinate_cell : ∀ f ∈ I, f.IsHomogeneous 1 → f = 0) {l : Fin N} {j₀ : ℕ}
    (pair_to_vector_embedding : ∀ (f : exponential_map_posdef N O) (e j : ℕ), f.IsHomogeneous 1 → f ∉ I.comap (map O.subtype) ⊔ Ideal.span {C π} → X l ^ e * f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π ^ j} → j ≤ j₀)
    {a : Fin N → K} (h : good_ring O I 1 (linear_map_preserves_reduction a)) (i : Fin N) : π.1 ^ j₀ * a i ∈ O := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨k, max_valuation⟩ := Finite.exists_max fun i => O.valuation (a i)
  choose b hb using fun i => (O.valuation_le_iff _ _).1 (max_valuation i)
  by_cases z : a k ∈ O
  · exact mul_mem (pow_mem π.2 _) (hb i ▸ mul_mem (b i).2 z)
  have a0 : a k ≠ 0 := fun q => z (q ▸ zero_mem O)
  obtain ⟨c, aeval_tower_composition_algebra_tower_analytic_eval⟩ : ∃ c : O, c.1 * a k = 1 := ⟨⟨_, (O.mem_or_inv_mem _).resolve_left z⟩, inv_mul_cancel₀ a0⟩
  obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := c) (fun q => by simp [q] at aeval_tower_composition_algebra_tower_analytic_eval) pi
  obtain ⟨e, f, -, q⟩ := h l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (pair_to_vector_embedding (linear_map_preserves_reduction b) e j (linear_form_is_homogeneous_one_hilbert_function_linear_forms b) (fun m => by
    obtain ⟨t, s, p1, p2, main_composite_result_height_bounds⟩ := index_var hom m 1
    rw [homogeneous_component_id (linear_form_is_homogeneous_one_hilbert_function_linear_forms b), map_injective _ O.subtype_injective ((coordinate_cell _ p1 (p2.map _)).trans (map_zero _).symm), zero_add] at main_composite_result_height_bounds
    have := congrArg (eval (Pi.single k 1)) main_composite_result_height_bounds
    rw [eval_single_at_linear_form, map_mul, eval_C, show b k = 1 from Subtype.ext ((mul_eq_right₀ a0).1 (hb k))] at this
    exact pi.not_isUnit (IsUnit.of_mul_eq_one _ this.symm))
    (Submodule.mem_sup.2 ⟨X l ^ e * linear_map_preserves_reduction b - C (u.1 * π ^ j) * f, by
      rw [Ideal.mem_comap, map_sub, map_mul, map_mul, map_pow, map_X, map_C, linear_form_commutes_with_map, show (fun i => O.subtype (b i)) = (u.1 * π ^ j).1 • a from _root_.funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hb i, mul_left_comm, aeval_tower_composition_algebra_tower_analytic_eval, mul_one]; rfl, eval_finsupp_smul, mul_left_comm]
      exact (mul_sub _ _ _ : C (u.1 * π ^ j).1 * (_ - _) = _) ▸ I.mul_mem_left _ q,
      _, Ideal.mul_mem_right f _ (Ideal.mem_span_singleton'.2 ⟨C u.1, by rw [map_mul, map_pow]⟩), sub_add_cancel _ _⟩))
  have w : (u⁻¹.1.1 : K) * u.1.1 = 1 := congrArg Subtype.val u.inv_mul
  rw [show π.1 ^ (j + r) * a i = π.1 ^ r * (b i * u⁻¹.1.1) by
    push_cast at aeval_tower_composition_algebra_tower_analytic_eval
    rw [← hb i]
    linear_combination (π.1 ^ r * b i * u⁻¹.1.1) * aeval_tower_composition_algebra_tower_analytic_eval - (π.1 ^ (j + r) * b i * a k) * w]
  exact mul_mem (pow_mem π.2 _) (mul_mem (b i).2 u⁻¹.1.2)

theorem integrality_gluing [IsDiscreteValuationRing O] {t : K} (t0 : t ≠ 0) (h : ∀ a, good_ring O I 1 (linear_map_preserves_reduction a) → ∀ i, t * a i ∈ O) : ∃ g : GL (Fin N) K, (∀ i j, g.val i j ∈ O) ∧ (∀ i, good_ring O I 1 (linear_map_preserves_reduction ((g⁻¹).val i))) ∧
    ∀ a, good_ring O I 1 (linear_map_preserves_reduction (a ᵥ* (g⁻¹).val)) → ∀ i, a i ∈ O := by
  let Λ : Submodule O (Fin N → K) := ⟨⟨⟨{a | good_ring O I 1 (linear_map_preserves_reduction a)}, fun {x y} a b => (congrArg (good_ring O I 1) (linear_form_additive x y)).mpr (good_ring.add a b)⟩, by simpa [linear_map_preserves_reduction] using good_ring.zero_2 1⟩,
    fun c a p => (congrArg (good_ring O I 1) (eval_finsupp_smul c.1 a)).mpr ((good_ring.C c).mul p)⟩
  have e : ∀ i, Pi.single i 1 ∈ Λ := fun i => (congrArg (good_ring O I 1) ((linear_form_single_is_X i).trans (map_X O.subtype i).symm)).mpr (.of_le_pow_two (isHomogeneous_X _ i))
  haveI : Submodule.IsLattice K Λ := ⟨(Submodule.fg_span (Set.finite_range fun i => (Pi.single i t⁻¹ : Fin N → K))).of_le fun a p =>
      (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h a p i⟩, _root_.funext fun j => by
        simpa [Finset.sum_apply, Pi.single_apply, Algebra.smul_def] using (mul_right_comm t (a j) t⁻¹).trans (by rw [mul_inv_cancel₀ t0, one_mul])⟩,
    top_unique ((Pi.basisFun K _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => (Pi.basisFun_apply K _ i).symm ▸ e i)))⟩
  let b := Module.finBasisOfFinrankEq O Λ ((Submodule.IsLattice.finrank_of_pi K Λ).trans (Fintype.card_fin N))
  have r : ∀ a : Λ, (fun i => (b.repr a i).1) ᵥ* (of fun i => (b i).1) = a.1 := fun a => by
    rw [vecMul_eq_sum, ← congrArg Subtype.val (b.sum_repr a), Submodule.coe_sum]
    rfl
  have o : (of fun i j => (b.repr ⟨_, e i⟩ j).1) * (of fun i => (b i).1) = 1 := _root_.funext fun i => (r ⟨_, e i⟩).trans (identity_matrix_row_is_single i).symm
  refine ⟨⟨_, _, o, mul_eq_one_comm.1 o⟩, fun i j => Subtype.prop _, fun i => (b i).2, fun a p i => ?_⟩
  have := congrArg (· ᵥ* of fun i j => (b.repr ⟨_, e i⟩ j).1) (r ⟨a ᵥ* of fun i => (b i).1, p⟩)
  simp only [vecMul_vecMul, mul_eq_one_comm.1 o, vecMul_one] at this
  exact congrFun this i ▸ Subtype.prop _

theorem alg_indep_elim {π : O} (pi_ne_zero_3 : π.1 ≠ 0) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {g : GL (Fin N) K} (gi : ∀ i j, g.val i j ∈ O) (subring_of_pairs : ∀ i, good_ring O I 1 (linear_map_preserves_reduction ((g⁻¹).val i)))
    {a : Fin N → O} (h : truncation_cone_approximation ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (linear_map_preserves_reduction a)) : good_ring O I 1 (linear_map_preserves_reduction ((π.1⁻¹ • fun i => (a i).1) ᵥ* (g⁻¹).val)) := fun l => by
  obtain ⟨r, m⟩ : linear_map_preserves_reduction (fun j => (⟨_, gi l j⟩ : O)) ∈ (((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}).colon {linear_map_preserves_reduction a}).radical :=
    sum_mem fun j _ => Ideal.mul_mem_left _ _ ((h j).imp fun e q => Submodule.mem_colon_singleton.2 q)
  obtain ⟨j, p, _, q, s⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 m)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 q
  have k := hom _ (lift_2 g p) (r + 1)
  rw [eq_sub_of_add_eq s, smul_eq_mul] at k
  simp only [map_sub, map_mul, map_pow, linear_form_commutes_with_map, aeval_matrix_mul_vecMul, map_C, algHom_C, algebraMap_eq, homogeneousComponent_C_mul] at k
  rw [show (fun j => O.subtype ⟨_, gi l j⟩) ᵥ* (g⁻¹).val = Pi.single l 1 from (congrFun g.mul_inv l).trans (identity_matrix_row_is_single l), linear_form_single_is_X, homogeneous_component_id ((isHomogeneous_X_pow l r).mul (linear_form_is_homogeneous_one_hilbert_function_linear_forms _))] at k
  obtain ⟨e, f, u, v⟩ := good_ring.comp (fun i => ⟨linear_form_is_homogeneous_one_hilbert_function_linear_forms _, subring_of_pairs i⟩) (r + 1) c l
  refine ⟨e + r, f, u, ?_⟩
  have w : (C π.1⁻¹ : exponential_map_posdef N K) * C (O.subtype π) = 1 := by rw [← map_mul]; exact (congrArg C (inv_mul_cancel₀ pi_ne_zero_3)).trans C_1
  convert I.add_mem (I.mul_mem_left (C π.1⁻¹ * X l ^ e) k) v using 1
  rw [smul_vecMul, eval_finsupp_smul, show (fun i => O.subtype (a i)) = fun i => (a i).1 from rfl]
  linear_combination (X l ^ e * homogeneousComponent (r + 1) (aeval (fun i => linear_map_preserves_reduction ((g⁻¹).val i)) (map O.subtype c))) * w

end ideal_saturation_main_theorems.F.linear_forms_and_integrality_conditions
