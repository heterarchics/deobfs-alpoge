import Proofs.cone_bound_implication_chain
import Proofs.homogeneous_poly_analysis
import Proofs.independent_gradient_equations

noncomputable section

open Metric Set Filter Topology Module

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private def multilinear_map_from_polynomial_matrix {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    complex_vector_main_multivariable_approximation R →ₗ[ℂ] complex_vector_main_multivariable_approximation P where
  toFun := eval_polynomial_family σ y
  map_add' c d := by
    funext l
    simp [eval_polynomial_family, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [eval_polynomial_family, Finset.mul_sum, mul_assoc]

private lemma linear_map_coeq_cone_bound_implication_chain {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) :
    multilinear_map_from_polynomial_matrix σ y c = eval_polynomial_family σ y c := rfl

private def cone_orthogonal_submodule (C : Cone N n) (y : complex_vector_main_multivariable_approximation N) : Submodule ℂ (complex_vector_main_multivariable_approximation N) where
  carrier := {V | C.busemann_retraction_structure y V}
  add_mem' {V W} hV hW j := by
    have h1 : braid_vector (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : braid_vector (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show braid_vector (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : braid_vector (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show braid_vector (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma linear_independence_kernel_transfer {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma value_field_kernel_containment {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    LinearMap.ker (multilinear_map_from_polynomial_matrix C.value y) ≤ LinearMap.ker (multilinear_map_from_polynomial_matrix C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, linear_map_coeq_cone_bound_implication_chain] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma value_map_range_dimension {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    finrank ℂ (LinearMap.range (multilinear_map_from_polynomial_matrix C.value y)) = n + 1 := by
  have h : multilinear_map_from_polynomial_matrix C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, linear_map_coeq_cone_bound_implication_chain, Finset.sum_apply]
    simp [eval_polynomial_family, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma range_le_orthogonal_submodule {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    LinearMap.range (multilinear_map_from_polynomial_matrix C.field y) ≤ cone_orthogonal_submodule C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma orthogonal_submodule_finrank (hC : cone_regularization_property) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    finrank ℂ (cone_orthogonal_submodule C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, h_deformation, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : cone_orthogonal_submodule C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :=
    le_antisymm (fun W hW => h_deformation _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma range_eq_orthogonal_submodule {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.nondegenerate_locus) :
    LinearMap.range (multilinear_map_from_polynomial_matrix C.field y) = cone_orthogonal_submodule C.toCone y := by
  refine le_antisymm (C.range_le_orthogonal_submodule hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma reverse_inclusion_implies_interior {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set)
    (h : cone_orthogonal_submodule C.toCone y ≤ LinearMap.range (multilinear_map_from_polynomial_matrix C.field y)) : y ∈ C.nondegenerate_locus := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma kernel_field_le_kernel_value (hC : cone_regularization_property) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.nondegenerate_locus) :
    LinearMap.ker (multilinear_map_from_polynomial_matrix C.field y) ≤ LinearMap.ker (multilinear_map_from_polynomial_matrix C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (multilinear_map_from_polynomial_matrix C.field y)
  have fatou_component := LinearMap.finrank_range_add_finrank_ker (multilinear_map_from_polynomial_matrix C.value y)
  rw [C.range_eq_orthogonal_submodule hy, C.orthogonal_submodule_finrank hC hy.1] at hf
  rw [C.value_map_range_dimension hy.1] at fatou_component
  exact (Submodule.eq_of_le_of_finrank_eq (C.value_field_kernel_containment hy.1) (by omega)).symm.le

private lemma euler_derivation_exists {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) : ∃ d : complex_vector_main_multivariable_approximation C.R,
    eval_polynomial_family C.field y d = y ∧ eval_polynomial_family C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma value_cons_identity {y : complex_vector_main_multivariable_approximation N} {d : complex_vector_main_multivariable_approximation C.R}
    (hd : eval_polynomial_family C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → complex_vector_main_multivariable_approximation C.R) :
    C.weierstrass_triple y c = fun a => eval_polynomial_family C.value y ((Fin.cons d c : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.weierstrass_triple, hd]

private lemma field_cons_identity {y : complex_vector_main_multivariable_approximation N} {d : complex_vector_main_multivariable_approximation C.R} (hd : eval_polynomial_family C.field y d = y)
    (c : Fin n → complex_vector_main_multivariable_approximation C.R) : (Fin.cons y fun j => eval_polynomial_family C.field y (c j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) =
      fun a => eval_polynomial_family C.field y ((Fin.cons d c : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma linear_combination_transfer {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) {m : ℕ} (d d' : Fin m → complex_vector_main_multivariable_approximation C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, eval_polynomial_family C.value y (d a) = ∑ b, M a b • eval_polynomial_family C.value y (d' b)) (a : Fin m) :
    eval_polynomial_family C.field y (d a) = ∑ b, M a b • eval_polynomial_family C.field y (d' b) := by
  have h1 : multilinear_map_from_polynomial_matrix C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, linear_map_coeq_cone_bound_implication_chain]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.value_field_kernel_containment hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, linear_map_coeq_cone_bound_implication_chain] at h2
  exact sub_eq_zero.mp h2

private lemma span_range_eq_value_range {y : complex_vector_main_multivariable_approximation N} {c : Fin n → complex_vector_main_multivariable_approximation C.R} (hc : C.polynomial_basis_property y c) :
    Submodule.span ℂ (Set.range (C.weierstrass_triple y c)) = LinearMap.range (multilinear_map_from_polynomial_matrix C.value y) := by
  obtain ⟨d, -, hd⟩ := C.euler_derivation_exists hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.value_cons_identity hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.value_map_range_dimension hc.1]

private lemma exists_spanning_tuple {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) : ∃ c, C.polynomial_basis_property y c := by
  obtain ⟨d₀, hf, fatou_component⟩ := C.euler_derivation_exists hy
  have he : eval_polynomial_family C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (multilinear_map_from_polynomial_matrix C.value y) := h0
    have := C.value_field_kernel_containment hy hk
    rw [LinearMap.mem_ker, linear_map_coeq_cone_bound_implication_chain, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → complex_vector_main_multivariable_approximation C.R,
      LinearIndependent ℂ fun a => eval_polynomial_family C.value y ((Fin.cons d₀ c : Fin (m + 1) → complex_vector_main_multivariable_approximation C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → complex_vector_main_multivariable_approximation C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (multilinear_map_from_polynomial_matrix C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨eval_polynomial_family C.value y ((Fin.cons d₀ c : Fin (m + 1) → complex_vector_main_multivariable_approximation C.R) a),
        LinearMap.mem_range_self (multilinear_map_from_polynomial_matrix C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.value_map_range_dimension hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have height_invariance_under_field_embedding := hx.map' W.subtype (Submodule.ker_subtype W)
      convert height_invariance_under_field_embedding using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, linear_map_coeq_cone_bound_implication_chain]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.value_cons_identity fatou_component c]; exact hc⟩

private lemma value_field_decomposition {y : complex_vector_main_multivariable_approximation N} {c : Fin n → complex_vector_main_multivariable_approximation C.R} (hc : C.polynomial_basis_property y c) (b : complex_vector_main_multivariable_approximation C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), eval_polynomial_family C.value y b = a₀ • C.weierstrass_triple y c 0 + ∑ j, a j • eval_polynomial_family C.value y (c j) ∧
      eval_polynomial_family C.field y b = a₀ • y + ∑ j, a j • eval_polynomial_family C.field y (c j) := by
  obtain ⟨d₀, hf, fatou_component⟩ := C.euler_derivation_exists hc.1
  have hb : eval_polynomial_family C.value y b ∈ Submodule.span ℂ (Set.range (C.weierstrass_triple y c)) := by
    rw [C.span_range_eq_value_range hc]
    exact LinearMap.mem_range_self (multilinear_map_from_polynomial_matrix C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have complex_sign_to_zmod2 : ∀ a : Fin (n + 1), eval_polynomial_family C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        eval_polynomial_family C.value y ((Fin.cons d₀ c : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.value_cons_identity fatou_component c]
  have subfield_membership_2 := C.linear_combination_transfer hc.1 (fun _ => b) (Fin.cons d₀ c) _ complex_sign_to_zmod2 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.weierstrass_triple]
  · rw [subfield_membership_2, Fin.sum_univ_succ]
    simp [hf]

private lemma interior_iff_cone_condition (hC : cone_regularization_property) {y : complex_vector_main_multivariable_approximation N} {c : Fin n → complex_vector_main_multivariable_approximation C.R} (hc : C.polynomial_basis_property y c) :
    y ∈ C.nondegenerate_locus ↔ C.matrix_submodule_retraction y (Fin.cons y fun j => eval_polynomial_family C.field y (c j)) := by
  obtain ⟨d₀, hf, fatou_component⟩ := C.euler_derivation_exists hc.1
  rw [C.field_cons_identity hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.range_le_orthogonal_submodule hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.value_cons_identity fatou_component c] at hli
    exact linear_independence_kernel_transfer (multilinear_map_from_polynomial_matrix C.field y) (multilinear_map_from_polynomial_matrix C.value y) (C.kernel_field_le_kernel_value hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.reverse_inclusion_implies_interior hc.1
    have hle : Submodule.span ℂ (Set.range fun a => eval_polynomial_family C.field y ((Fin.cons d₀ c : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R) a))
        ≤ cone_orthogonal_submodule C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.orthogonal_submodule_finrank hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (multilinear_map_from_polynomial_matrix C.field y) _)

private lemma scalar_mul_preserves_cone (hC : cone_regularization_property) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.nondegenerate_locus) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.nondegenerate_locus := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.cone_set := (hs a ha).1
  apply C.reverse_inclusion_implies_interior hay
  intro V hV
  have h_busemann_retraction_2 : C.busemann_retraction_structure y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (multilinear_map_from_polynomial_matrix C.field y) := by
    rw [C.range_eq_orthogonal_submodule hy]
    exact h_busemann_retraction_2
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have house_pow_le_pow_house : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [linear_map_coeq_cone_bound_implication_chain, eval_polynomial_family, Pi.smul_apply, smul_eq_mul,
    bounded_height_framework.main_multivariable_approximation.homogeneous_poly_analysis.eval_smul_homogeneous_height_chain_conjectures (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma sum_transpose_symplectic_identity_continuity {k M : ℕ} : Continuous (gram_matrix_of_function : (Fin k → complex_vector_main_multivariable_approximation M) → ℝ) := by
  unfold gram_matrix_of_function
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → complex_vector_main_multivariable_approximation M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma squared_norm_continuous_on_complex_vectors {M : ℕ} : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation M → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma norm_pos_on_sphere {M : ℕ} {y : complex_vector_main_multivariable_approximation M} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold squared_norm_sum_main_multivariable_approximation
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma compose_continuous {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R) :
    Continuous fun y : complex_vector_main_multivariable_approximation N => eval_polynomial_family σ y c := by
  unfold eval_polynomial_family
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma pair_continuous (c : Fin n → complex_vector_main_multivariable_approximation C.R) : Continuous fun x => C.weierstrass_triple x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.weierstrass_triple, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.weierstrass_triple, Fin.cons_succ]
    exact compose_continuous _ _

private lemma continuous_cons_section (c : Fin n → complex_vector_main_multivariable_approximation C.R) :
    Continuous fun x => (Fin.cons x fun j => eval_polynomial_family C.field x (c j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using compose_continuous C.field (c j)

private lemma local_existence_of_approximating_map (hG : weight_bound_properties) (hC : cone_regularization_property) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.nondegenerate_locus) :
    ∃ A, ∀ᶠ x in 𝓝[C.cone_set] y, C.from_rows_cols_matrix_identities x A := by
  obtain ⟨c, hc⟩ := C.exists_spanning_tuple hy.1
  set F : complex_vector_main_multivariable_approximation N → Fin (n + 1) → complex_vector_main_multivariable_approximation N := fun x => Fin.cons x fun j => eval_polynomial_family C.field x (c j)
  have hFc : Continuous F := C.continuous_cons_section c
  have hVc : Continuous fun x => C.weierstrass_triple x c := C.pair_continuous c
  have hq : Continuous fun x => squared_norm_sum_main_multivariable_approximation x ^ ((n + 1) * C.k) * gram_matrix_of_function (F x) :=
    (squared_norm_continuous_on_complex_vectors.pow _).mul (sum_transpose_symplectic_identity_continuity.comp hFc)
  have pair_weight_measure_pos : 0 < gram_matrix_of_function (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.interior_iff_cone_condition hC hc).mp hy).2.2
  have h_busemann_retraction_2 : 0 < gram_matrix_of_function (C.weierstrass_triple y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < squared_norm_sum_main_multivariable_approximation y := norm_pos_on_sphere hy.1.1
  set g := gram_matrix_of_function (C.weierstrass_triple y c)
  set q := squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * C.k) * gram_matrix_of_function (F y)
  have pos_power_term : 0 < q := mul_pos (pow_pos hny _) pair_weight_measure_pos
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have exp_nilpotent_intertiner : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < gram_matrix_of_function (C.weierstrass_triple x c) :=
    continuousAt_const.eventually_lt (sum_transpose_symplectic_identity_continuity.comp hVc).continuousAt h_busemann_retraction_2
  have h2 : ∀ᶠ x in 𝓝 y, gram_matrix_of_function (C.weierstrass_triple x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (squared_norm_sum_main_multivariable_approximation x ^ ((n + 1) * C.k) * gram_matrix_of_function (F x)) := by
    refine (sum_transpose_symplectic_identity_continuity.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [exp_nilpotent_intertiner, div_mul_cancel₀ _ pos_power_term.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x h_d2_x_zero
  intro b
  obtain ⟨d, bilinear_form_action_on_basis, h_forall_k_j⟩ := C.euler_derivation_exists hx
  have hbx : C.polynomial_basis_property x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.weierstrass_triple x b a ∈ Submodule.span ℂ (Set.range (C.weierstrass_triple x c)) := by
    intro a
    rw [C.span_range_eq_value_range hbx, C.value_cons_identity h_forall_k_j b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have complex_sign_to_zmod2 : C.weierstrass_triple x b = fun a => ∑ e, M a e • C.weierstrass_triple x c e := funext fun a => (hM a).symm
  have subfield_membership_2 : (Fin.cons x fun j => eval_polynomial_family C.field x (b j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => eval_polynomial_family C.field x ((Fin.cons d c : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R) a) :=
      C.field_cons_identity bilinear_form_action_on_basis c
    rw [C.field_cons_identity bilinear_form_action_on_basis b, hF']
    funext a
    refine C.linear_combination_transfer hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.value_cons_identity h_forall_k_j b, C.value_cons_identity h_forall_k_j c] at h
    exact h.symm
  rw [complex_sign_to_zmod2, subfield_membership_2, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * gram_matrix_of_function (C.weierstrass_triple x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (squared_norm_sum_main_multivariable_approximation x ^ ((n + 1) * C.k) * gram_matrix_of_function (F x))) :=
        mul_le_mul_of_nonneg_left h_d2_x_zero.le (by positivity)
    _ = _ := by ring

private lemma analyticAt_matrix_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma analyticAt_matrix_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analyticAt_matrix_det hM).inv h₀).mul (analyticAt_matrix_det fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma analytic_interior_extension (hC : cone_regularization_property) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t₀ : complex_vector_main_multivariable_approximation n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.nondegenerate_locus) (hF : ∀ᶠ t in 𝓝 t₀, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)) :
    ∃ c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.polynomial_basis_property (χ t) (c t) ∧ ∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (pigeonhole_large_coordinate j) := by
  have hF₀ : C.matrix_submodule_retraction (χ t₀) (analytic_jacobian_extension χ t₀) := hF.self_of_nhds
  have aeval_height_bound_height_valuation_bounds : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (homogeneous_poly_analysis.analytic_at_mv_poly_eval p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : complex_vector_main_multivariable_approximation C.R, eval_polynomial_family C.field (χ t₀) d = analytic_jacobian_extension χ t₀ a := by
    intro a
    have hmem : analytic_jacobian_extension χ t₀ a ∈ cone_orthogonal_submodule C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.range_eq_orthogonal_submodule hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : complex_vector_main_multivariable_approximation n → Fin (n + 1) → complex_vector_main_multivariable_approximation N := fun t a => eval_polynomial_family C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = analytic_jacobian_extension χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := gradient_system_rank.exists_nonsingular_sigma (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : complex_vector_main_multivariable_approximation n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have analytic_at_m : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, eval_polynomial_family]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (aeval_height_bound_height_valuation_bounds _)
  have det_bound_divisibility : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (analyticAt_matrix_det analytic_at_m).continuousAt.eventually_ne hβ
  set w : Fin n → complex_vector_main_multivariable_approximation n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (pigeonhole_large_coordinate j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (pigeonhole_large_coordinate j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (complex_vector_main_multivariable_approximation N) (pigeonhole_large_coordinate j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → complex_vector_main_multivariable_approximation n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (analyticAt_matrix_inverse analytic_at_m hβ b a)).mul analyticAt_const
  · filter_upwards [hF, det_bound_divisibility] with t chi_in_weighted_set hdt
    have existence_special_eigenvector : χ t ∈ C.cone_set := chi_in_weighted_set.1
    have hli : LinearIndependent ℂ (B t) := gradient_system_rank.independent_of_nonsingular_submatrix (B t) β hdt
    have h_deformation : Submodule.span ℂ (Set.range (B t)) = cone_orthogonal_submodule C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.range_le_orthogonal_submodule existence_special_eigenvector (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.orthogonal_submodule_finrank hC existence_special_eigenvector]
    have subfield_membership_2 : ∀ j, eval_polynomial_family C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (pigeonhole_large_coordinate j) := by
      intro j
      have hmem : fderiv ℂ χ t (pigeonhole_large_coordinate j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [h_deformation]
        have h1 := chi_in_weighted_set.2.1 j.succ
        simp only [analytic_jacobian_extension, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have h_vec_mul_zero_2 : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← h_vec_mul_zero_2, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← linear_map_coeq_cone_bound_implication_chain, map_sum]
      simp only [map_smul, linear_map_coeq_cone_bound_implication_chain]
      rw [hgm]
      exact hg
    refine ⟨⟨existence_special_eigenvector, ?_⟩, subfield_membership_2⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.euler_derivation_exists existence_special_eigenvector
    rw [C.value_cons_identity hd₂]
    have h2 := C.field_cons_identity hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => eval_polynomial_family C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) =
        analytic_jacobian_extension χ t := by
      simp only [subfield_membership_2]
      rfl
    rw [h3] at h2
    exact linear_independence_kernel_transfer (multilinear_map_from_polynomial_matrix C.value (χ t)) (multilinear_map_from_polynomial_matrix C.field (χ t)) (C.value_field_kernel_containment existence_special_eigenvector)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R) (h2 ▸ chi_in_weighted_set.2.2)

end Pair

theorem main_theorem_cone_bound_implication_chain_4 : prop_a_weight_bound_to_norm_equivalence := by
  intro hG hC N n C y hy
  refine ⟨C.exists_spanning_tuple hy, fun c hc => ⟨C.value_field_decomposition hc, C.interior_iff_cone_condition hC hc⟩,
    fun hi => ⟨fun a ha => C.scalar_mul_preserves_cone hC hi ha, C.local_existence_of_approximating_map hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.analytic_interior_extension hC χ t₀ hχ (h0 ▸ hi) hF

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
