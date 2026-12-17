import Mathlib
import Background.kahler_differential_basis
import Background.kahler_differential_etale
import Background.formally_smooth_kahler
import Background.prime_ideal_intersection

open scoped TensorProduct

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

section h_section_3

private theorem tensor_zero_implies_in_maximal_ideal {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : Type*} [Fintype n]
    (tower_function_growth_tower_construction : Module.Basis n A M) (x : M)
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x = 0) (i : n) :
    tower_function_growth_tower_construction.repr x i ∈ IsLocalRing.maximalIdeal A := by
  classical
  obtain ⟨make_tuple, h_dim_bound⟩ : ∃ make_tuple : Module.Basis n (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ j, make_tuple j = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] tower_function_growth_tower_construction j :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) tower_function_growth_tower_construction, fun j => by simp⟩
  have v_le_bound_expr : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have coeff_map_2 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, coeff_map_2, mul_one]
  have h_scaled_card_sum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = ∑ j : n, IsLocalRing.residue A (tower_function_growth_tower_construction.repr x j) • make_tuple j := by
    conv_lhs => rw [← tower_function_growth_tower_construction.sum_repr x]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [v_le_bound_expr, h_dim_bound j]
  have h2 : make_tuple.repr ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) i = 0 := by
    rw [h]
    simp
  rw [h_scaled_card_sum, Module.Basis.repr_sum_self] at h2
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact h2

private theorem determinant_residue_nonzero {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_j_is_valid_bound : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (A_j_is_valid_bound.det G) ≠ 0 := by
  classical
  obtain ⟨make_tuple, h_dim_bound⟩ : ∃ make_tuple : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, make_tuple i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] A_j_is_valid_bound i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) A_j_is_valid_bound, fun i => by simp⟩
  have v_le_bound_expr : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have coeff_map_2 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, coeff_map_2, mul_one]
  have h_matrix_def_2 : ∀ i j : ι, make_tuple.repr (B' j) i = IsLocalRing.residue A (A_j_is_valid_bound.toMatrix G i j) := by
    intro i j
    have h_eval_split : B' j = ∑ l : ι, IsLocalRing.residue A (A_j_is_valid_bound.repr (G j) l) • make_tuple l := by
      rw [hB' j]
      conv_lhs => rw [← A_j_is_valid_bound.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [v_le_bound_expr, h_dim_bound l]
    rw [h_eval_split, Module.Basis.repr_sum_self, Module.Basis.toMatrix_apply]
  have det_bound_divisibility : make_tuple.det (⇑B') = IsLocalRing.residue A (A_j_is_valid_bound.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact h_matrix_def_2 i j
  rw [← det_bound_divisibility]
  exact (make_tuple.isUnit_det B').ne_zero

private theorem kahler_differential_zero_implies_maximal_mul (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (tower_function_growth_tower_construction : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_max_image : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] (z : A) (hz : z ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A z = 0) :
    z ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨lie_exp_nilpotent_decomposition, ideal_eq_max_times_j⟩ : ∃ lie_exp_nilpotent_decomposition : Ideal A, lie_exp_nilpotent_decomposition = IsLocalRing.maximalIdeal A * J := ⟨_, rfl⟩
  have h_maximal_lie : ∀ c ∈ IsLocalRing.maximalIdeal A, ∀ u ∈ J, c * u ∈ lie_exp_nilpotent_decomposition := by
    intro c hc u hu
    rw [ideal_eq_max_times_j]
    exact Ideal.mul_mem_mul hc hu
  have h_lie_exp_le_j : lie_exp_nilpotent_decomposition ≤ J := by
    rw [ideal_eq_max_times_j]
    exact Ideal.mul_le_right
  have h_smul_eq_mul_mk : ∀ (c : A) (x : A ⧸ lie_exp_nilpotent_decomposition), c • x = Ideal.Quotient.mk lie_exp_nilpotent_decomposition c * x := by
    intro c x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have forall_commute : ∀ c u : A,
      c • (Ideal.Quotient.mk lie_exp_nilpotent_decomposition u) = Ideal.Quotient.mk lie_exp_nilpotent_decomposition (c * u) := by
    intro c u
    rw [h_smul_eq_mul_mk, ← map_mul]
  have h_delta_bound_4 : ∀ a ∈ lie_exp_nilpotent_decomposition, (Ideal.Quotient.mkₐ A J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h_lie_exp_le_j ha)
  let sympl_alg_hom : (A ⧸ lie_exp_nilpotent_decomposition) →ₐ[A] (A ⧸ J) :=
    Ideal.Quotient.liftₐ lie_exp_nilpotent_decomposition (Ideal.Quotient.mkₐ A J) h_delta_bound_4
  let ρ : (A ⧸ lie_exp_nilpotent_decomposition) →ₐ[k] (A ⧸ J) := sympl_alg_hom.restrictScalars k
  have h_quotient_eq_2 : ∀ a : A, sympl_alg_hom (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a) = Ideal.Quotient.mk J a := fun _ => rfl
  have exists_retraction : ∀ a : A, ρ (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_surjective_9 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk lie_exp_nilpotent_decomposition a, exists_retraction a⟩
  have h_ker_quotient_ring : RingHom.ker (ρ : (A ⧸ lie_exp_nilpotent_decomposition) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro u hu v boolean_component_weight
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      have h1 : Ideal.Quotient.mk J a = 0 := by
        rw [← exists_retraction a]
        exact RingHom.mem_ker.mp hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hb : b ∈ J := by
      have h1 : Ideal.Quotient.mk J b = 0 := by
        rw [← exists_retraction b]
        exact RingHom.mem_ker.mp boolean_component_weight
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h_maximal_lie a (h_max_image ha) b hb
  have H_product_rule : ∀ u v : A ⧸ lie_exp_nilpotent_decomposition, sympl_alg_hom u = 0 → sympl_alg_hom v = 0 → u * v = 0 := by
    intro u v hu boolean_component_weight
    have hmem : u * v ∈ RingHom.ker (ρ : (A ⧸ lie_exp_nilpotent_decomposition) →+* (A ⧸ J)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hu) (RingHom.mem_ker.mpr boolean_component_weight)
    rw [h_ker_quotient_ring] at hmem
    simpa using hmem
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ lie_exp_nilpotent_decomposition), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surjective_9 ⟨2, h_ker_quotient_ring⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surjective_9 ⟨2, h_ker_quotient_ring⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  have sigma_left_inverse : ∀ c : A ⧸ J, sympl_alg_hom (σ c) = c := fun c => hσ c
  have h_forall_a : ∀ a : A,
      sympl_alg_hom (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a)) = 0 := by
    intro a
    rw [map_sub, h_quotient_eq_2 a, sigma_left_inverse (Ideal.Quotient.mk J a), sub_self]
  have h_forall_statement : ∀ (c : k) (a : A),
      Ideal.Quotient.mk lie_exp_nilpotent_decomposition (c • a) = c • Ideal.Quotient.mk lie_exp_nilpotent_decomposition a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ lie_exp_nilpotent_decomposition)]
  have h_forall : ∀ (c : k) (a : A),
      Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ J)]
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b : A,
      Ideal.Quotient.mk lie_exp_nilpotent_decomposition (a + b) - σ (Ideal.Quotient.mk J (a + b))
        = (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a))
          + (Ideal.Quotient.mk lie_exp_nilpotent_decomposition b - σ (Ideal.Quotient.mk J b)) := by
    intro a b
    simp only [map_add]
    ring
  have h_forall_3 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk lie_exp_nilpotent_decomposition (c • a) - σ (Ideal.Quotient.mk J (c • a))
        = (RingHom.id k) c • (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a)) := by
    intro c a
    show Ideal.Quotient.mk lie_exp_nilpotent_decomposition (c • a) - σ (Ideal.Quotient.mk J (c • a))
      = c • (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a))
    rw [h_forall_statement c a, h_forall c a, map_smul, smul_sub]
  have h_q_prime_def : ∀ a b : A,
      Ideal.Quotient.mk lie_exp_nilpotent_decomposition (a * b) - σ (Ideal.Quotient.mk J (a * b))
        = a • (Ideal.Quotient.mk lie_exp_nilpotent_decomposition b - σ (Ideal.Quotient.mk J b))
          + b • (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a)) := by
    intro a b
    have hz2 := H_product_rule (Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a))
      (Ideal.Quotient.mk lie_exp_nilpotent_decomposition b - σ (Ideal.Quotient.mk J b)) (h_forall_a a) (h_forall_a b)
    rw [h_smul_eq_mul_mk a, h_smul_eq_mul_mk b]
    simp only [map_mul]
    linear_combination -hz2
  obtain ⟨derivation_witness, h_derivation_3⟩ : ∃ D : Derivation k A (A ⧸ lie_exp_nilpotent_decomposition),
      ∀ a : A, D a = Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a) :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.Quotient.mk lie_exp_nilpotent_decomposition a - σ (Ideal.Quotient.mk J a)
        map_add' := bound_add_diophantine_approximation_bounds_7
        map_smul' := h_forall_3 } h_q_prime_def, fun _ => rfl⟩
  have log_ratio_nonneg : ∀ a : A,
      derivation_witness.liftKaehlerDifferential (KaehlerDifferential.D k A a) = derivation_witness a := by
    intro a
    simp [Derivation.liftKaehlerDifferential_comp_D]
  have hcomp : ∀ ω : KaehlerDifferential k A,
      sympl_alg_hom (derivation_witness.liftKaehlerDifferential ω) = 0 := by
    have existence_of_differentiable_determinant_function : (⊤ : Submodule A (KaehlerDifferential k A)) ≤
        LinearMap.ker (sympl_alg_hom.toLinearMap.comp derivation_witness.liftKaehlerDifferential) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro y ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      show sympl_alg_hom (derivation_witness.liftKaehlerDifferential (KaehlerDifferential.D k A a)) = 0
      rw [log_ratio_nonneg a, h_derivation_3 a]
      exact h_forall_a a
    intro ω
    have h2 := existence_of_differentiable_determinant_function (Submodule.mem_top : ω ∈ ⊤)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact h2
  have h_deg : ∀ i : n,
      tower_function_growth_tower_construction.repr (KaehlerDifferential.D k A z) i ∈ IsLocalRing.maximalIdeal A :=
    fun i => tensor_zero_implies_in_maximal_ideal tower_function_growth_tower_construction (KaehlerDifferential.D k A z) h0 i
  have h_good_structure_bound : ∀ i : n, ∃ u : A, u ∈ J ∧
      derivation_witness.liftKaehlerDifferential (tower_function_growth_tower_construction i) = Ideal.Quotient.mk lie_exp_nilpotent_decomposition u := by
    intro i
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (derivation_witness.liftKaehlerDifferential (tower_function_growth_tower_construction i))
    refine ⟨u, ?_, hu.symm⟩
    have h1 : sympl_alg_hom (Ideal.Quotient.mk lie_exp_nilpotent_decomposition u) = 0 := by
      rw [hu]
      exact hcomp (tower_function_growth_tower_construction i)
    rw [h_quotient_eq_2 u] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hsum : derivation_witness.liftKaehlerDifferential (KaehlerDifferential.D k A z) = 0 := by
    conv_lhs => rw [← tower_function_growth_tower_construction.sum_repr (KaehlerDifferential.D k A z)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, u_in_recurrence, hu⟩ := h_good_structure_bound i
    rw [map_smul, hu, forall_commute, Ideal.Quotient.eq_zero_iff_mem]
    exact h_maximal_lie _ (h_deg i) u u_in_recurrence
  have quotient_mk : Ideal.Quotient.mk lie_exp_nilpotent_decomposition z
      = derivation_witness.liftKaehlerDifferential (KaehlerDifferential.D k A z) := by
    rw [log_ratio_nonneg z, h_derivation_3 z, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have h_aux_5 : Ideal.Quotient.mk lie_exp_nilpotent_decomposition z = 0 := by
    rw [quotient_mk, hsum]
  rw [← ideal_eq_max_times_j]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h_aux_5

private theorem kaehler_differential_generates_ideal (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (tower_function_growth_tower_construction : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_j_fg : J.FG)
    (h_max_image : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (h_deformation : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) := by
  classical
  have max_ideal_smul_j : (IsLocalRing.maximalIdeal A • J : Ideal A)
      = IsLocalRing.maximalIdeal A * J := by
    rw [Ideal.smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have reduce_polynomial_identity_to_S : J ≤ Ideal.span (Set.range x) ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [max_ideal_smul_j]
      intro y hy
      have hy' := h_deformation y hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c, hc⟩ := hy'
      obtain ⟨c', hc'⟩ : ∃ c' : Fin r → A, ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * x i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (x i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (x i),
          KaehlerDifferential.kaehler_differential_mul_residue, hc' i]
        exact h_max_image (hxJ i)
      have h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y - ∑ i, c' i * x i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have h_mem_iff_5 : y - ∑ i, c' i * x i ∈ J :=
        Submodule.sub_mem _ hy
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxJ i))
      have hsq := kahler_differential_zero_implies_maximal_mul k A tower_function_growth_tower_construction J h_max_image _ h_mem_iff_5 h0
      have hrw : y = (y - ∑ i, c' i * x i) + ∑ i, c' i * x i := by ring
      rw [hrw]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hsq) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h_bot_ne_top : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have h_pair_in_s_2 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      have hz : (1 : A) = 0 := by simp at h_pair_in_s_2
      exact one_ne_zero hz
    exact Submodule.le_of_le_smul_of_le_jacobson_bot h_j_fg
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) h_bot_ne_top).ge reduce_polynomial_identity_to_S
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxJ i

private theorem localization_ideal_map_invariance {S : Type*} [CommRing S] {T₁ T₂ : Type*}
    [CommRing T₁] [CommRing T₂] [Algebra S T₁] [Algebra S T₂] (g₁ d : S)
    [IsLocalization (Submonoid.powers g₁) T₁]
    [IsLocalization (Submonoid.powers (g₁ * d)) T₂] (I J : Ideal S)
    (h : Ideal.map (algebraMap S T₁) I = Ideal.map (algebraMap S T₁) J) :
    Ideal.map (algebraMap S T₂) I = Ideal.map (algebraMap S T₂) J := by
  have hgu : IsUnit (algebraMap S T₂ (g₁ * d)) :=
    IsLocalization.map_units (M := Submonoid.powers (g₁ * d)) T₂
      ⟨g₁ * d, Submonoid.mem_powers _⟩
  rw [map_mul] at hgu
  have h_is_unit_map : IsUnit (algebraMap S T₂ g₁) := isUnit_of_mul_isUnit_left hgu
  have h_im_pos_2 : ∀ y : Submonoid.powers g₁, IsUnit (algebraMap S T₂ (y : S)) := by
    rintro ⟨y, m, rfl⟩
    show IsUnit (algebraMap S T₂ (g₁ ^ m))
    rw [map_pow]
    exact h_is_unit_map.pow m
  obtain ⟨F, hF⟩ : ∃ F : T₁ →+* T₂, F.comp (algebraMap S T₁) = algebraMap S T₂ :=
    ⟨IsLocalization.lift (M := Submonoid.powers g₁) (S := T₁) h_im_pos_2,
      RingHom.ext fun x => IsLocalization.lift_eq h_im_pos_2 x⟩
  calc Ideal.map (algebraMap S T₂) I
      = Ideal.map F (Ideal.map (algebraMap S T₁) I) := by rw [Ideal.map_map, hF]
    _ = Ideal.map F (Ideal.map (algebraMap S T₁) J) := by rw [h]
    _ = Ideal.map (algebraMap S T₂) J := by rw [Ideal.map_map, hF]

private theorem formally_etale_localization_det_unit (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (g : S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers g) T]
    (w : ι → S)
    (det_bound_divisibility : IsUnit (algebraMap S T
      ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :
    @Algebra.FormallyEtale (MvPolynomial ι k) T _ _
      (RingHom.toAlgebra
        (MvPolynomial.eval₂Hom ((algebraMap S T).comp (algebraMap k S))
          (fun j : ι => algebraMap S T (w j)))) := by
  classical
  let algebra_instance_14 : Algebra k T := ((algebraMap S T).comp (algebraMap k S)).toAlgebra
  let mv_poly_algebra : Algebra (MvPolynomial ι k) T :=
    ((algebraMap S T).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_tower_2 : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have scalar_tower_instance_2 : IsScalarTower (MvPolynomial ι k) S T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_scalar_tower_mv : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S T x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_formally_etale_7 : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  have h_formally_etale_5 : Algebra.FormallyEtale (MvPolynomial ι k) T :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S T
  have formally_smooth_2 : Algebra.FormallySmooth k T :=
    Algebra.FormallySmooth.comp k (MvPolynomial ι k) T
  have hdet' : IsUnit ((kaehler_differential_basis_integral_closure_kahler_differential k ι T).det
      fun i : ι => KaehlerDifferential.D k T (algebraMap S T (w i))) := by
    rw [← det_kahler_differential_compat k ι S T w]
    exact det_bound_divisibility
  have h := formally_etale_instance_of_unit_det (kaehler_differential_basis_integral_closure_kahler_differential k ι T)
    (fun i : ι => algebraMap S T (w i)) hdet'
  exact h

end h_section_3

section Criterion

theorem ideal_eq_span_from_kahler_generators (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k A] (n : Type*) [Fintype n]
    (b : Module.Basis n A (KaehlerDifferential k A)) (J : Ideal A) (h_j_fg : J.FG)
    (h_max_image : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (h_deformation : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) :=
  kaehler_differential_generates_ideal k A b J h_j_fg h_max_image r x hxJ h_deformation

end Criterion

section NormalForm

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  [IsNoetherianRing S] (I q : Ideal S) [q.IsPrime]

theorem localization_away_finite_kahler_generators
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = mv_polynomial_var_image k ι S i) ∧
      IsUnit (algebraMap S (Localization.Away g)
        ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))) := by
  classical
  have h_formally_etale_12 : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let mv_poly_alg_2 : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_scalar_tower_9 : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have is_scalar_tower : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_formally_etale_3 : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have h_map_maximal_ideal : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  have h_ideal_map_le_maximal : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← h_map_maximal_ideal]
    exact Ideal.map_mono hIq
  obtain ⟨q_parameter, htF⟩ : I.FG := IsNoetherian.noetherian I
  have span_range_le_cone : Ideal.span (↑(q_parameter.image (algebraMap S A)) : Set A)
      = Ideal.map (algebraMap S A) I := by
    rw [Finset.coe_image, ← htF, Ideal.map_span]
  obtain ⟨decomp_result, h_lin_ind_b, h_li, h_alg_indep_b⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑(q_parameter.image (algebraMap S A)) : Set A)))
  have b_finite : decomp_result.Finite :=
    Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) h_lin_ind_b
  let _ : Fintype decomp_result := b_finite.fintype
  choose pre h_adic_bound h_subst_bound using fun v : decomp_result => h_lin_ind_b v.2
  have exists_pre_image : ∀ v : decomp_result, ∃ t : S, t ∈ q_parameter ∧ algebraMap S A t = pre v := by
    intro v
    have boolean_component_weight := h_adic_bound v
    rw [Finset.mem_coe, Finset.mem_image] at boolean_component_weight
    obtain ⟨t, ht, height_one_spectrum_of_maximal⟩ := boolean_component_weight
    exact ⟨t, ht, height_one_spectrum_of_maximal⟩
  choose integral_element_in_valuation_ring_monic_poly_invertibility_enve h_monic_poly h_invertibility using exists_pre_image
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card decomp_result) → S,
      ∀ i, s i = integral_element_in_valuation_ring_monic_poly_invertibility_enve ((Fintype.equivFin decomp_result).symm i) := ⟨_, fun _ => rfl⟩
  have h_sym_in_implies : ∀ i, s i ∈ I := by
    intro i
    rw [hs i, ← htF]
    exact Submodule.subset_span (Finset.mem_coe.mpr (h_monic_poly _))
  have h_sum_elim_eq_2 : (fun i : Fin (Fintype.card decomp_result) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i)))
      = fun i : Fin (Fintype.card decomp_result) =>
        (((Fintype.equivFin decomp_result).symm i : decomp_result) :
          IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    funext i
    rw [hs i, h_invertibility]
    exact h_subst_bound _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card decomp_result) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    rw [h_sum_elim_eq_2]
    exact h_alg_indep_b.comp _ (Fintype.equivFin decomp_result).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card decomp_result) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) = decomp_result := by
    rw [h_sum_elim_eq_2]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin decomp_result).symm i).2
    · intro boolean_component_weight
      exact ⟨(Fintype.equivFin decomp_result) ⟨v, boolean_component_weight⟩, by simp⟩
  have hxJ : ∀ i, algebraMap S A (s i) ∈ Ideal.map (algebraMap S A) I := fun i =>
    Ideal.mem_map_of_mem _ (h_sym_in_implies i)
  have hgen : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A a) '' (↑(q_parameter.image (algebraMap S A)) : Set A)) := by
    intro y hy
    rw [← span_range_le_cone] at hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
    rw [← hf, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ham : a ∈ IsLocalRing.maximalIdeal A := by
      refine h_ideal_map_le_maximal ?_
      rw [← span_range_le_cone]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    have heq : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (f a • a)
        = IsLocalRing.residue A (f a) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      rw [smul_eq_mul, mul_comm,
        KaehlerDifferential.kaehler_differential_mul_residue]
      exact ham
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩)
  have h_ideal_map_mem : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin (Fintype.card decomp_result) =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    intro y hy
    rw [hrange, h_li]
    exact hgen y hy
  have ideal_map_x : Ideal.map (algebraMap S A) I
      = Ideal.span (Set.range fun i : Fin (Fintype.card decomp_result) => algebraMap S A (s i)) :=
    kaehler_differential_generates_ideal k A (kaehler_differential_basis_integral_closure_kahler_differential k ι A) (Ideal.map (algebraMap S A) I)
      (IsNoetherian.noetherian _) h_ideal_map_le_maximal
      (Fintype.card decomp_result) (fun i => algebraMap S A (s i)) hxJ h_ideal_map_mem
  obtain ⟨h_residue_basis, h_dim_bound⟩ : ∃ h_residue_basis : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, h_residue_basis i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (kaehler_differential_basis_integral_closure_kahler_differential k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (kaehler_differential_basis_integral_closure_kahler_differential k ι A),
      fun i => by simp⟩
  obtain ⟨h_witness_35, B, h_degree_bound_9, log_height_bound_5⟩ := extend_linear_independent_to_basis h_residue_basis (Fintype.card decomp_result)
    (fun i : Fin (Fintype.card decomp_result) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hind
  have h_card_eq_degree : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin (Fintype.card decomp_result) ⊕ {j : ι // j ∈ h_witness_35}) :=
    Module.finrank_eq_card_basis B
  have card_ge_two : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis h_residue_basis
  have h_card_sum_4 : Fintype.card {j : ι // j ∈ h_witness_35} + Fintype.card {j : ι // ¬ (j ∈ h_witness_35)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ h_witness_35))
  rw [Fintype.card_sum, Fintype.card_fin] at h_card_eq_degree
  have card_le_four_2 : Fintype.card {j : ι // ¬ (j ∈ h_witness_35)} = Fintype.card decomp_result := by omega
  have e : {j : ι // ¬ (j ∈ h_witness_35)} ≃ Fin (Fintype.card decomp_result) := Fintype.equivFinOfCardEq card_le_four_2
  obtain ⟨τ, equiv_witness, imag_part_lower_bound⟩ : ∃ τ : Fin (Fintype.card decomp_result) ⊕ {j : ι // j ∈ h_witness_35} ≃ ι,
      (∀ l : Fin (Fintype.card decomp_result), τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ h_witness_35}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ h_witness_35})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ h_witness_35))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, h_pos_weight, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ h_witness_35 → w j = mv_polynomial_var_image k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ h_witness_35)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ h_witness_35 then mv_polynomial_var_image k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have h_bound_ge : ∀ x : Fin (Fintype.card decomp_result) ⊕ {j : ι // j ∈ h_witness_35},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [h_degree_bound_9 l, equiv_witness l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [log_height_bound_5 j, imag_part_lower_bound j, h_pos_weight (j : ι) j.2, h_dim_bound (j : ι), kaehler_differential_basis_apply,
        algebra_map_commutes_with_construction]
  have h_reindex_eq_one : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, h_bound_ge (τ.symm i), Equiv.apply_symm_apply]
  have h_nonzero_det := determinant_residue_nonzero (kaehler_differential_basis_integral_closure_kahler_differential k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) h_reindex_eq_one
  have h_det_factorization : algebraMap S A ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (kaehler_differential_basis_integral_closure_kahler_differential k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    det_kahler_differential_compat k ι S A w
  have h_det_not_in_q : ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
    intro hgq
    apply h_nonzero_det
    rw [← h_det_factorization, IsLocalRing.residue_eq_zero_iff, ← h_map_maximal_ideal]
    exact Ideal.mem_map_of_mem _ hgq
  have h_ideal_span_3 : Ideal.map (algebraMap S A) (Ideal.span (w '' (↑(h_witness_35ᶜ) : Set ι)))
      = Ideal.map (algebraMap S A) I := by
    rw [Ideal.map_span, ideal_map_x]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : ¬ (j ∈ h_witness_35) := Finset.mem_compl.mp (Finset.mem_coe.mp hj)
      have w_nonzero : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
      exact ⟨e ⟨j, hj'⟩, by rw [w_nonzero]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨w ((e.symm i : ι)), ⟨(e.symm i : ι), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (e.symm i).2)
      · have w_nonzero : w ((e.symm i : ι)) = s (e (e.symm i)) := hwn (e.symm i)
        rw [w_nonzero, Equiv.apply_symm_apply]
  obtain ⟨g₁, h_fg_ideals_equal, h_ideals_equal⟩ := fg_ideals_equal_after_localization_away q A
    (Ideal.span (w '' (↑(h_witness_35ᶜ) : Set ι))) I
    (Submodule.fg_span (Set.Finite.image w (Finset.finite_toSet _)))
    (IsNoetherian.noetherian I) h_ideal_span_3
  refine ⟨g₁ * ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)), w,
    h_witness_35ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hmem with h1 | h2
    · exact h_fg_ideals_equal h1
    · exact h_det_not_in_q h2
  · intro j hj
    have hj' : ¬ (j ∈ h_witness_35) := Finset.mem_compl.mp hj
    have w_nonzero : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [w_nonzero]
    exact h_sym_in_implies _
  · exact localization_ideal_map_invariance g₁
      ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) _ _ h_ideals_equal
  · intro j hj
    have hj' : j ∈ h_witness_35 := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, h_pos_weight j hj'⟩
  · have hu : IsUnit (algebraMap S
        (Localization.Away (g₁ *
          ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))))
        (g₁ * ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :=
      IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

theorem localization_away_formally_etale_polynomial
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = mv_polynomial_var_image k ι S i) ∧
      @Algebra.FormallyEtale (MvPolynomial ι k) (Localization.Away g) _ _
        (RingHom.toAlgebra
          (MvPolynomial.eval₂Hom
            ((algebraMap S (Localization.Away g)).comp (algebraMap k S))
            (fun j : ι => algebraMap S (Localization.Away g) (w j)))) := by
  classical
  obtain ⟨g, w, T, hgq, hwI, is_unit_preserved_under_ring_map, hypothesis_name, det_bound_divisibility⟩ :=
    localization_away_finite_kahler_generators k ι S I q A hIq
  exact ⟨g, w, T, hgq, hwI, is_unit_preserved_under_ring_map, hypothesis_name,
    formally_etale_localization_det_unit k ι S g (Localization.Away g) w det_bound_divisibility⟩

end NormalForm

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
