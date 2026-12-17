module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_alg_hom_commute {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_commutes_with_alg_hom_derivation_height_main_2 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, aeval_alg_hom_commute]

private theorem derivation_aeval_chain_rule_approximation_maps (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem derivation_jacobian_formula {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← derivation_aeval_chain_rule_approximation_maps, h i, map_zero]⟩⟩

theorem exists_homogeneous_component_matching_at_coordinate {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have h_power_eq : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel h_power_eq] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace gluing_data_structure_derivation_height_main

theorem pointed_stalk_hom.representative_satisfies_representative_relation (P : ω.pointed_stalk_hom L) : P.compatibility_condition_extension_data_boundedness P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ne_zero_of_equiv {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) : x ≠ 0 := h.1
theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.smul {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) {u : L} (hu : u ≠ 0) : P.compatibility_condition_extension_data_boundedness (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul {P : ω.pointed_stalk_hom L} {x y} (h : P.compatibility_condition_extension_data_boundedness x) (h' : P.compatibility_condition_extension_data_boundedness y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext {P Q : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) (h' : Q.compatibility_condition_extension_data_boundedness x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) : has_empty_index ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem aeval_rep_vanishes_iff [Algebra E L] {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing (hρ : aeval_scaling_coefficients ρ) {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (aeval_rep_vanishes_iff h he).1 (P.2.1 i)
theorem pointed_stalk_hom.common_zero_gives_projective_point (hρ : aeval_scaling_coefficients ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : has_empty_index ω.Λ x) : ∃ P : ω.pointed_stalk_hom L, P.compatibility_condition_extension_data_boundedness x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem pointed_stalk_hom.projective_point_has_nonvanishing_representative (hρ : aeval_scaling_coefficients ρ) (P : ω.pointed_stalk_hom L) : ∃ o x, ω.base_point_condition o x ∧ P.compatibility_condition_extension_data_boundedness x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.smul (pointed_stalk_hom.representative_satisfies_representative_relation P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ h⟩, h⟩
omit [Algebra k E] in
theorem pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : aeval_scaling_coefficients σ)
    {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) : P.is_pull_family σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => aeval_rep_vanishes_iff h (hσ i).choose_spec

private theorem derivation_form_equals_bilinear_form (hρ : aeval_scaling_coefficients ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.base_point_condition o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.gen_element_of_index_schanuel_main_existence a o x D = ratio_expression ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, ho.2.2 i, mul_zero]
  have hyI : has_empty_index ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (derivation_jacobian_formula (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have delta_bound_hypothesis := ω.kind_one_indicator L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (ω.homogeneous a o l) u x
  simp only [ratio_expression, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at delta_bound_hypothesis
  simp only [ratio_expression, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, delta_bound_hypothesis, mul_zero, add_zero]
  ring

theorem derivation_independent_of_representative (hρ : aeval_scaling_coefficients ρ) {P : ω.pointed_stalk_hom L} {x y o o'} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y)
    (ho : ω.base_point_condition o x) (ho' : ω.base_point_condition o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.gen_element_of_index_schanuel_main_existence a o x D = ω.gen_element_of_index_schanuel_main_existence a o' y D := by
  obtain ⟨u, hu, hyx⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hx hy
  rw [derivation_form_equals_bilinear_form hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [ratio_expression, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, ho'.1, ho'.2.1]

theorem derivation_explicit_sum_formula (hρ : aeval_scaling_coefficients ρ) {o} {x : Fin (r + 1) → L} (ho : ω.base_point_condition o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.gen_element_of_index_schanuel_main_existence a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [derivation_form_equals_bilinear_form hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [ratio_expression, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def pointed_stalk_hom.structure_equivalence_under_substitution (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.pointed_stalk_hom K) (p : ω.pointed_stalk_hom L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem pointed_stalk_hom.base_change_iff_aeval_vanishing [Algebra E K] [Algebra E L] {P : ω.pointed_stalk_hom K} {p : ω.pointed_stalk_hom L} {ξ x b} (hP : P.compatibility_condition_extension_data_boundedness ξ)
    (hp : p.compatibility_condition_extension_data_boundedness x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.structure_equivalence_under_substitution E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate q b _ le_rfl
    rw [← homogeneous_form_eval_diophantine_approximation_main_2 L x hx]
    refine (aeval_rep_vanishes_iff hp hq').1 (h q' _ hq' ((aeval_rep_vanishes_iff hP hq').2 ?_))
    rw [homogeneous_form_eval_diophantine_approximation_main_2 K ξ hξ, hq]
  · intro h q e hq h0
    exact (aeval_rep_vanishes_iff hp hq).2 (h q ((aeval_rep_vanishes_iff hP hq).1 h0))

omit [Algebra k E] in
theorem pointed_stalk_hom.structure_equivalence_under_substitution.ne_zero_of_equiv [Algebra E K] [Algebra E L] {P : ω.pointed_stalk_hom K} {p : ω.pointed_stalk_hom L} {ξ x b}
    (h : P.structure_equivalence_under_substitution E p) (hP : P.compatibility_condition_extension_data_boundedness ξ) (hp : p.compatibility_condition_extension_data_boundedness x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (aeval_rep_vanishes_iff hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((aeval_rep_vanishes_iff hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem pointed_stalk_hom.base_change_exists_under_alg_hom (hρ : aeval_scaling_coefficients ρ) (f : L →ₐ[k] L') {P : ω.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) :
    ∃ Q : ω.pointed_stalk_hom L', Q.compatibility_condition_extension_data_boundedness fun l => f (x l) := by
  refine pointed_stalk_hom.common_zero_gives_projective_point hρ (fun i => ?_) ?_
  · rw [aeval_alg_hom_commute, pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def pointed_stalk_hom.base_change_index (hρ : aeval_scaling_coefficients ρ) (P : ω.pointed_stalk_hom L) : Fin (r + 1) :=
  Classical.choose (pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ P)

def pointed_stalk_hom.base_change_point (hρ : aeval_scaling_coefficients ρ) (P : ω.pointed_stalk_hom L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ P))

theorem pointed_stalk_hom.base_change_point_properties (hρ : aeval_scaling_coefficients ρ) (P : ω.pointed_stalk_hom L) :
    ω.base_point_condition (P.base_change_index hρ) (P.base_change_point hρ) ∧ P.compatibility_condition_extension_data_boundedness (P.base_change_point hρ) :=
  Classical.choose_spec (Classical.choose_spec (pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ P))

namespace group_structure_data
variable (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ)

def base_change_map_on_ideal (hρ : aeval_scaling_coefficients ρ) (f : L →ₐ[k] L') (P : G.pointed_stalk_hom L) : G.pointed_stalk_hom L' :=
  Classical.choose (pointed_stalk_hom.base_change_exists_under_alg_hom hρ f (pointed_stalk_hom.representative_satisfies_representative_relation P))

theorem base_change_map_on_ideal_spec (hρ : aeval_scaling_coefficients ρ) (f : L →ₐ[k] L') {P : G.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) :
    (base_change_map_on_ideal G hρ f P).compatibility_condition_extension_data_boundedness fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation P) h
  have := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.smul (Classical.choose_spec (pointed_stalk_hom.base_change_exists_under_alg_hom hρ f (pointed_stalk_hom.representative_satisfies_representative_relation P)))
    ((map_ne_zero f).2 hu)
  have h_sum_elim_eq_2 : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [h_sum_elim_eq_2]
  exact this

theorem base_change_map_on_ideal_additive (hρ : aeval_scaling_coefficients ρ) (f : L →ₐ[k] L') (P Q : G.pointed_stalk_hom L) :
    base_change_map_on_ideal G hρ f (P - Q) = base_change_map_on_ideal G hρ f P - base_change_map_on_ideal G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (pointed_stalk_hom.representative_satisfies_representative_relation P) (pointed_stalk_hom.representative_satisfies_representative_relation Q)
  have h1 := base_change_map_on_ideal_spec G hρ f (G.sound L P Q _ _ (pointed_stalk_hom.representative_satisfies_representative_relation P) (pointed_stalk_hom.representative_satisfies_representative_relation Q) j l hjl)
  have kernel_nonzero : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [aeval_commutes_with_alg_hom_derivation_height_main_2]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (base_change_map_on_ideal G hρ f P) (base_change_map_on_ideal G hρ f Q) _ _ (base_change_map_on_ideal_spec G hρ f (pointed_stalk_hom.representative_satisfies_representative_relation P))
    (base_change_map_on_ideal_spec G hρ f (pointed_stalk_hom.representative_satisfies_representative_relation Q)) j l kernel_nonzero
  simp only [aeval_commutes_with_alg_hom_derivation_height_main_2] at h2
  exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 h2


def map (hρ : aeval_scaling_coefficients ρ) (f : L →ₐ[k] L') : G.pointed_stalk_hom L →+ G.pointed_stalk_hom L' :=
  AddMonoidHom.ofMapSub (G.base_change_map_on_ideal hρ f) (G.base_change_map_on_ideal_additive hρ f)
theorem base_change_map_ideal_hom_spec (f : L →ₐ[k] L') {P : G.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) : (G.map hρ f P).compatibility_condition_extension_data_boundedness fun l => f (x l) :=
  base_change_map_on_ideal_spec G hρ f h
theorem sub_map_map (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.pointed_stalk_hom L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (base_change_map_ideal_hom_spec G hρ f' (base_change_map_ideal_hom_spec G hρ f (pointed_stalk_hom.representative_satisfies_representative_relation P))) (base_change_map_ideal_hom_spec G hρ (f'.comp f) (pointed_stalk_hom.representative_satisfies_representative_relation P))
theorem exp_map_injective (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := base_change_map_ideal_hom_spec G hρ f (pointed_stalk_hom.representative_satisfies_representative_relation P)
  have h2 := base_change_map_ideal_hom_spec G hρ f (pointed_stalk_hom.representative_satisfies_representative_relation Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h2 h1
  obtain ⟨o, -, ho⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition (pointed_stalk_hom.representative_satisfies_representative_relation Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (by rw [← hc]; exact pointed_stalk_hom.representative_satisfies_representative_relation P) (pointed_stalk_hom.compatibility_condition_extension_data_boundedness.smul (pointed_stalk_hom.representative_satisfies_representative_relation Q) hc0)
theorem base_change_map_ideal_hom_range (f : L →ₐ[k] L') {P : G.pointed_stalk_hom L'} {x b} (h : P.compatibility_condition_extension_data_boundedness x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul (base_change_map_ideal_hom_spec G hρ f (pointed_stalk_hom.representative_satisfies_representative_relation Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← aeval_alg_hom_commute, hxw, pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.representative_satisfies_nonvanishing_condition h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (base_change_map_ideal_hom_spec G hρ f hQ) (by rw [hxw]; exact h)⟩

def submodule_x (hρ : aeval_scaling_coefficients ρ) (a : Fin ω.g) (D : Derivation k L L) : G.pointed_stalk_hom L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.gen_element_of_index_schanuel_main_existence a (P.base_change_index hρ) (P.base_change_point hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.base_change_point_properties hρ).2 (Q.base_change_point_properties hρ).2
      ((P - Q).base_change_point_properties hρ).2 (P.base_change_point_properties hρ).1 (Q.base_change_point_properties hρ).1
      ((P - Q).base_change_point_properties hρ).1 a D
theorem p_map_decomposition (a : Fin ω.g) (D : Derivation k L L) {P : G.pointed_stalk_hom L} {o x} (h : P.compatibility_condition_extension_data_boundedness x) (ho : ω.base_point_condition o x) :
    G.submodule_x hρ a D P = ω.gen_element_of_index_schanuel_main_existence a o x D :=
  derivation_independent_of_representative hρ (P.base_change_point_properties hρ).2 h (P.base_change_point_properties hρ).1 ho a D
theorem monic_preserved_under_field_map (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.pointed_stalk_hom L) : G.submodule_x hρ a D' (G.map hρ f P) = f (G.submodule_x hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ P
  have hfo : ω.base_point_condition o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [aeval_alg_hom_commute, ho.2.2 i, map_zero]⟩
  rw [p_map_decomposition G hρ a D' (base_change_map_ideal_hom_spec G hρ f hx) hfo, p_map_decomposition G hρ a D hx ho]
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, h, aeval_alg_hom_commute, map_sum, map_mul]

theorem difference_evaluation_exists {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.pointed_stalk_hom K} {p q : G.pointed_stalk_hom L} (x y : Fin (r + 1) → A) (hP : P.compatibility_condition_extension_data_boundedness fun l => i (x l))
    (hQ : Q.compatibility_condition_extension_data_boundedness fun l => i (y l)) (hp : p.compatibility_condition_extension_data_boundedness fun l => φ (x l)) (hq : q.compatibility_condition_extension_data_boundedness fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).compatibility_condition_extension_data_boundedness (fun l => i (z l)) ∧ (p - q).compatibility_condition_extension_data_boundedness fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have kernel_nonzero : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [aeval_commutes_with_alg_hom_derivation_height_main_2]
      intro h0
      apply hjl
      rw [aeval_commutes_with_alg_hom_derivation_height_main_2, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l kernel_nonzero
    simp only [aeval_commutes_with_alg_hom_derivation_height_main_2] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [aeval_commutes_with_alg_hom_derivation_height_main_2] at this
    exact this

private theorem iterated_aeval_compose {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aeval_alg_hom_commute ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_sum_elim_eq_2 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_sum_elim_eq_2, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem relation_preserved_under_map_subtraction [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.pointed_stalk_hom K}
    {p : G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution E p) (c : G.pointed_stalk_hom E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).structure_equivalence_under_substitution E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have h_alg_map_in_e := base_change_map_ideal_hom_spec G hρ (IsScalarTower.toAlgHom k E K) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  have supported_by_k := base_change_map_ideal_hom_spec G hρ (IsScalarTower.toAlgHom k E L) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ p
  have hPb : P.1.rep b ≠ 0 :=
    pointed_stalk_hom.structure_equivalence_under_substitution.ne_zero_of_equiv h (pointed_stalk_hom.representative_satisfies_representative_relation P) hpx (by rw [hxb]; exact one_ne_zero)
  have h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ((P.1.rep b)⁻¹ • P.1.rep) := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.smul (pointed_stalk_hom.representative_satisfies_representative_relation P) (inv_ne_zero hPb)
  have hS := (pointed_stalk_hom.base_change_iff_aeval_vanishing h_boundedness_2 hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, relative_measure_of_cell_submodule, hjl⟩ := G.complete L p _ _ _ hpx supported_by_k
  have kernel_nonzero : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j relative_measure_of_cell_submodule) ≠ 0 := by
    rw [← iterated_aeval_compose]
    intro h0
    exact hjl (by rw [← iterated_aeval_compose]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ h_boundedness_2 h_alg_map_in_e j relative_measure_of_cell_submodule kernel_nonzero
  have hpz := G.sound L p _ _ _ hpx supported_by_k j relative_measure_of_cell_submodule hjl
  intro q e hq h0
  have k_nonneg := (aeval_rep_vanishes_iff hPz hq).1 h0
  refine (aeval_rep_vanishes_iff hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [iterated_aeval_compose] using k_nonneg)
  rw [aeval_bind₁] at this
  simpa only [iterated_aeval_compose] using this

end group_structure_data
end gluing_data_structure_derivation_height_main
end valuation_height_bounds_4.derivation_height_main
