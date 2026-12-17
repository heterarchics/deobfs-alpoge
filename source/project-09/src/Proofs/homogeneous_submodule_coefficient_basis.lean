module
public import Proofs.homogeneous_system_bounds

public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

namespace homogeneous_submodule_coefficient_map

variable {K : Type} [Field K] {q N : ℕ}

theorem degree_map_injective : Function.Injective (bounded_composition_main_development.to_finsupp : bounded_composition_main_development q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [bounded_composition_main_development.to_finsupp] using this

theorem degree_map_equals_N (μ : bounded_composition_main_development q N) : μ.to_finsupp.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [bounded_composition_main_development.to_finsupp] using μ.2

theorem degree_N_surjective {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : bounded_composition_main_development q N, μ.to_finsupp = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [bounded_composition_main_development.to_finsupp]

def fst_divisor_height : homogeneousSubmodule (Fin q) K N →ₗ[K] bounded_composition_main_development q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.to_finsupp
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem coeff_linear_map_injective : Function.Injective (fst_divisor_height : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := degree_N_surjective hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem coeff_linear_map_surjective : Function.Surjective (fst_divisor_height : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.to_finsupp (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (degree_map_equals_N μ)
  · funext ν
    simp only [fst_divisor_height, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [degree_map_injective.ne hμ]
    · simp

def homogeneous_monomial_basis : Basis (bounded_composition_main_development q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective fst_divisor_height ⟨coeff_linear_map_injective, coeff_linear_map_surjective⟩)

theorem repr_homogeneous_submodule_coeff (p : homogeneousSubmodule (Fin q) K N) (μ : bounded_composition_main_development q N) :
    homogeneous_monomial_basis.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.to_finsupp := by
  simp [homogeneous_monomial_basis, fst_divisor_height]

theorem toMatrix_eq_toMatrix_of_homogeneous_submodule (v : bounded_composition_main_development q N → homogeneousSubmodule (Fin q) K N) :
    mv_polynomial_coefficient_matrix (fun k => (v k : MvPolynomial (Fin q) K)) = homogeneous_monomial_basis.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, repr_homogeneous_submodule_coeff]
  rfl

theorem basis_toMatrix_linearMap_mul {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end homogeneous_submodule_coefficient_map

open homogeneous_submodule_coefficient_map in
theorem homogeneous_dim_det_transformation_instance : homogeneous_submodule_coefficient_map := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis homogeneous_monomial_basis, fun G e he => ?_⟩
  classical
  let v : bounded_composition_main_development q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : mv_polynomial_coefficient_matrix e = homogeneous_monomial_basis.toMatrix v := toMatrix_eq_toMatrix_of_homogeneous_submodule v
  have h2 : (mv_polynomial_coefficient_matrix fun k => subst G (e k)) = homogeneous_monomial_basis.toMatrix (fun k => subst_linear_map G N (v k)) :=
    toMatrix_eq_toMatrix_of_homogeneous_submodule (fun k => subst_linear_map G N (v k))
  rw [h2, basis_toMatrix_linearMap_mul, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
