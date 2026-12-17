import Proofs.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

structure filtration_structure_witt_filtration_ideal_properties {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) : Prop where
  mono : Monotone Φ
  one : (1 : S) ∈ Φ 0
  mul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)

def graded_submodule_family (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section graded_submodule_family
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ}

theorem graded_submodule_family.zero_2 (γ : ℤ) : graded_submodule_family p m Φ ω γ 0 := by
  intro j _ I
  simp

theorem graded_submodule_family.mono (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ γ' : ℤ} (h : γ' ≤ γ) {a} (ha : graded_submodule_family p m Φ ω γ a) :
    graded_submodule_family p m Φ ω γ' a := by
  intro j hj I
  refine hΦ.mono ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

theorem graded_submodule_family.add [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ : ℤ} {a b}
    (ha : graded_submodule_family p m Φ ω γ a) (hb : graded_submodule_family p m Φ ω γ b) : graded_submodule_family p m Φ ω γ (a + b) ∧ graded_submodule_family p m Φ ω γ (-a) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).1 γ a b ha hb

theorem graded_submodule_family.mul [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ γ' : ℤ} {a b}
    (ha : graded_submodule_family p m Φ ω γ a) (hb : graded_submodule_family p m Φ ω γ' b) : graded_submodule_family p m Φ ω (γ + γ') (a * b) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.1 γ γ' a b ha hb

theorem graded_submodule_family.sub_2 [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ : ℤ} {a b}
    (ha : graded_submodule_family p m Φ ω γ a) (hb : graded_submodule_family p m Φ ω γ b) : graded_submodule_family p m Φ ω γ (a - b) := by
  rw [sub_eq_add_neg]
  exact (graded_submodule_family.add hSub hΦ ha (graded_submodule_family.add hSub hΦ hb hb).2).1

theorem graded_submodule_family.G_sum [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ : ℤ} {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, graded_submodule_family p m Φ ω γ (f i)) : graded_submodule_family p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (graded_submodule_family.zero_2 γ : graded_submodule_family p m Φ ω γ 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (graded_submodule_family.add hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem graded_submodule_family.one_2 (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) : graded_submodule_family p m Φ ω 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using hΦ.one
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos (p := p) (R := computable_with_exp_bound S fun _ : κ => m + 1) (hn := hj0), MvPolynomial.coeff_zero]
    exact zero_mem _

theorem graded_submodule_family.prod_2 [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {ι : Type}
    (s : Finset ι) (g : ι → ℤ) (f : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, graded_submodule_family p m Φ ω (g i) (f i)) : graded_submodule_family p m Φ ω (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (graded_submodule_family.one_2 hΦ : graded_submodule_family p m Φ ω 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact graded_submodule_family.mul hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem graded_submodule_family.pow [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ : ℤ} {a}
    (ha : graded_submodule_family p m Φ ω γ a) (n : ℕ) : graded_submodule_family p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using (graded_submodule_family.one_2 hΦ : graded_submodule_family p m Φ ω 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)))
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [e]
    exact graded_submodule_family.mul hSub hΦ ih ha

theorem graded_submodule_family.witt_vector_coeff_bound {γ : ℤ} (s : WittVector p S)
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    graded_submodule_family p m Φ ω γ (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hs j hj
  · exact zero_mem _

theorem graded_submodule_family.teichm_ller_lift (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {γ : ℤ} (a : κ)
    (h : ∀ j (hj : j < m + 1), (p : ℤ) ^ j * (γ - 2 * j) ≤ ω ⟨(a, j), hj⟩) :
    graded_submodule_family p m Φ ω γ (teichm_ller_lift p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := by omega
  have hc : (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : κ => m + 1) S a).coeff j = MvPolynomial.X (⟨(a, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) := by
    simp [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, hj]
    rfl
  rw [hc]
  by_cases h' : Finsupp.single (⟨(a, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1 = I
  swap
  · have : (MvPolynomial.X (⟨(a, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : computable_with_exp_bound S fun _ : κ => m + 1).coeff I = 0 := by
      erw [MvPolynomial.coeff_X', if_neg h']
    erw [this]
    exact zero_mem _
  · subst h'
    erw [MvPolynomial.coeff_X]
    try erw [if_pos rfl]
    refine hΦ.mono ?_ hΦ.one
    have := h j hj'
    have hw : Finsupp.weight ω (Finsupp.single (⟨(a, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1) =
        ω ⟨(a, j), hj'⟩ := by
      first
        | (rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp)
        | (erw [Finsupp.weight_single]; simp)
    erw [hw]
    linarith

theorem graded_submodule_family.monomial_2 [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {ι : Type}
    (γ : ι → ℤ) (z : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)) (h : ∀ l, graded_submodule_family p m Φ ω (γ l) (z l))
    (I' : spanning_communicator_condition fun _ : ι => m + 1) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    (ev S _ z (monomial I' 1)).coeff I ∈
      Φ (Finsupp.weight ω I - Finsupp.weight (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I') := by
  have key := (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.2 ι γ z h I' I
  have e : ev S (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) = ev K (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [e]
  exact key

theorem graded_submodule_family.eval [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (z : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (hf : ∀ b, graded_submodule_family p m Φ ω 0 (f b))
    (hz : ∀ l, graded_submodule_family p m Φ ω 0 (z l)) (F : MvPolynomial ι B) : graded_submodule_family p m Φ ω 0 (eval₂ f z F) := by
  induction F using MvPolynomial.induction_on with
  | C b => rw [eval₂_C]; exact hf b
  | add P Q hP hQ => rw [eval₂_add]; exact (graded_submodule_family.add hSub hΦ hP hQ).1
  | mul_X P n hP =>
    rw [eval₂_mul, eval₂_X]
    have := graded_submodule_family.mul hSub hΦ hP (hz n)
    rwa [add_zero] at this

theorem graded_submodule_family.eval_preserves_filtration_degree [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (z : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (hf : ∀ b, graded_submodule_family p m Φ ω 0 (f b))
    (hz : ∀ l, graded_submodule_family p m Φ ω (-1) (z l)) (F : MvPolynomial ι B) {d : ℕ} (hF : F.totalDegree ≤ d) :
    graded_submodule_family p m Φ ω (-d) (eval₂ f z F) := by
  classical
  rw [F.as_sum, eval₂_sum]
  refine graded_submodule_family.G_sum hSub hΦ _ _ fun s hs => ?_
  rw [eval₂_monomial]
  have H_product_rule : graded_submodule_family p m Φ ω (∑ i ∈ s.support, ((s i : ℕ) : ℤ) * (-1))
      (∏ i ∈ s.support, z i ^ s i) :=
    graded_submodule_family.prod_2 hSub hΦ s.support _ (fun i => z i ^ s i) fun i _ => graded_submodule_family.pow hSub hΦ (hz i) (s i)
  have hmul := graded_submodule_family.mul hSub hΦ (hf (F.coeff s)) H_product_rule
  refine graded_submodule_family.mono hΦ ?_ hmul
  have total_coeff_degree : (s.sum fun _ e => e) ≤ F.totalDegree := le_totalDegree hs
  have hsum : (∑ i ∈ s.support, ((s i : ℕ) : ℤ)) = ((s.sum fun _ e => e : ℕ) : ℤ) := by
    simp [Finsupp.sum]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, zero_add, hsum]
  omega

theorem graded_submodule_family.eval_difference_jacobian [CharP K p] (hSub : phase_map_structure_matrix_quadratic_forms_2) (hΦ : filtration_structure_witt_filtration_ideal_properties Φ) {ι B : Type}
    [Fintype ι] [CommRing B] (f : B →+* WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (x y : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (hf : ∀ b, graded_submodule_family p m Φ ω 0 (f b))
    (hx : ∀ l, graded_submodule_family p m Φ ω 0 (x l)) {γ : ℤ} (hγ : 0 ≤ γ) (hy : ∀ l, graded_submodule_family p m Φ ω γ (y l))
    (F : MvPolynomial ι B) :
    graded_submodule_family p m Φ ω γ (eval₂ f (fun l => x l + y l) F - eval₂ f x F) ∧
      graded_submodule_family p m Φ ω (2 * γ) (eval₂ f (fun l => x l + y l) F - eval₂ f x F -
        ∑ l, eval₂ f x (pderiv l F) * y l) := by
  classical
  have hxy : ∀ l, graded_submodule_family p m Φ ω 0 (x l + y l) :=
    fun l => (graded_submodule_family.add hSub hΦ (hx l) (graded_submodule_family.mono hΦ hγ (hy l))).1
  induction F using MvPolynomial.induction_on with
  | C b =>
    simp only [eval₂_C, sub_self, pderiv_C, eval₂_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨graded_submodule_family.zero_2 γ, graded_submodule_family.zero_2 _⟩
  | add P Q hP hQ =>
    have e1 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q) := by
      simp only [eval₂_add]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) -
        ∑ l, eval₂ f x (pderiv l (P + Q)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * y l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, e1]
    exact ⟨(graded_submodule_family.add hSub hΦ hP.1 hQ.1).1, (graded_submodule_family.add hSub hΦ hP.2 hQ.2).1⟩
  | mul_X P n hP =>
    have hs : ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        eval₂ f x P * y n + x n * ∑ l, eval₂ f x (pderiv l P) * y l := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro l _ hl
          simp [Pi.single_apply, Ne.symm hl]
        · simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        ring
    have e1 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * (x n + y n) + eval₂ f x P * y n := by
      simp only [eval₂_mul, eval₂_X]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) * x n +
          (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * y n := by
      rw [hs]; simp only [eval₂_mul, eval₂_X]; ring
    rw [e2, e1]
    have hPx := graded_submodule_family.eval hSub hΦ f x hf hx P
    have a1 := graded_submodule_family.mul hSub hΦ hP.1 (hxy n)
    have a2 := graded_submodule_family.mul hSub hΦ hPx (hy n)
    rw [add_zero] at a1
    rw [zero_add] at a2
    have box_power := graded_submodule_family.mul hSub hΦ hP.2 (hx n)
    have box_scalar_multiple := graded_submodule_family.mul hSub hΦ hP.1 (hy n)
    rw [add_zero] at box_power
    rw [← two_mul] at box_scalar_multiple
    exact ⟨(graded_submodule_family.add hSub hΦ a1 a2).1, (graded_submodule_family.add hSub hΦ box_power box_scalar_multiple).1⟩
end graded_submodule_family

section section_name_44
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def filter_ideal_mv_poly (p m : ℕ) (Ψ : ℤ → ℕ → Submodule K S) (n : ℤ) :
    Submodule K (computable_with_exp_bound S fun _ : μ => m + 1) where
  carrier := {f | ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ => m + 1 => p ^ v.1.2) d)}
  add_mem' := by
    intro a b ha hb d
    rw [MvPolynomial.coeff_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := by
    intro d
    simp
  smul_mem' := by
    intro c a ha d
    rw [MvPolynomial.coeff_smul]
    exact Submodule.smul_mem _ c (ha d)

theorem mv_poly_filtration_is_admissible {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S}
    (hmono : ∀ U a b, a ≤ b → Ψ a U ≤ Ψ b U) (h1 : (1 : S) ∈ Ψ 0 0)
    (hmul : ∀ a b U U', Ψ a U * Ψ b U' ≤ Ψ (a + b) (U + U')) :
    filtration_structure_witt_filtration_ideal_properties (filter_ideal_mv_poly (μ := μ) p m Ψ) := by
  classical
  refine ⟨fun a b hab f hf d => hmono _ a b hab (hf d), fun d => ?_, fun a b => ?_⟩
  · rw [MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simpa using h1
    · exact zero_mem _
  · rw [Submodule.mul_le]
    intro f hf g hg d
    rw [MvPolynomial.coeff_mul]
    refine Submodule.sum_mem _ fun matrix_of_pair_index huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have := hmul a b _ _ (Submodule.mul_mem_mul (hf matrix_of_pair_index.1) (hg matrix_of_pair_index.2))
    rwa [← map_add, huv] at this
end section_name_44

end bounded_height_framework_2.witt_vector_valuation_filtration.witt_filtration_ideal_properties
