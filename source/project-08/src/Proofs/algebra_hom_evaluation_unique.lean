module

public import Proofs.omega_dual_trace
public import Proofs.taylor_series_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace alg_hom_evaluation

open Polynomial omega_dual_trace

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem evaluation_mul_is_product (f g : image_subalgebra Y) : preimage_coeff Y (f * g) = bilinear_product_poly 𝓑 (preimage_coeff Y f) (preimage_coeff Y g) :=
  preimage_coeff_unique Y (by rw [← eval_single_mul, preimage_coeff_spec, preimage_coeff_spec]; rfl)

theorem evaluation_add_is_sum (f g : image_subalgebra Y) : preimage_coeff Y (f + g) = preimage_coeff Y f + preimage_coeff Y g :=
  preimage_coeff_unique Y (by rw [construction_additive, preimage_coeff_spec, preimage_coeff_spec]; rfl)

theorem evaluation_algebraMap (c : P.L) :
    preimage_coeff Y (algebraMap P.L (image_subalgebra Y) c) = fun l => if l = 0 then C c else 0 :=
  preimage_coeff_unique Y (by rw [eval_single_const_eq_algebraMap]; rfl)

def alg_hom_from_evaluation : image_subalgebra Y →ₐ[P.L] A where
  toFun f := lifted_linear_combination 𝓑 φ (preimage_coeff Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (image_subalgebra Y)), evaluation_algebraMap, eval_single_const_eq_algebraMap, map_one]
  map_mul' f g := by rw [evaluation_mul_is_product, eval_single_mul]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (image_subalgebra Y)), evaluation_algebraMap, eval_single_const_eq_algebraMap, map_zero]
  map_add' f g := by rw [evaluation_add_is_sum, construction_additive]
  commutes' c := by rw [evaluation_algebraMap, eval_single_const_eq_algebraMap]

theorem alg_hom_on_polynomial_tuple (a : Fin (𝓑.m + 1) → P.L[X]) (h : lifted_linear_combination 𝓑 Y.y a ∈ image_subalgebra Y) :
    alg_hom_from_evaluation Y φ ⟨_, h⟩ = lifted_linear_combination 𝓑 φ a := by
  change lifted_linear_combination 𝓑 φ (preimage_coeff Y ⟨_, h⟩) = _
  rw [preimage_coeff_unique Y rfl]

theorem alg_hom_on_basis_element (l : Fin (𝓑.m + 1)) : alg_hom_from_evaluation Y φ ⟨_, omega_mem_image_subalgebra Y l⟩ = φ (𝓑.ω l) := by
  have h : lifted_linear_combination 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [lifted_linear_combination, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : lifted_linear_combination 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [lifted_linear_combination, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← alg_hom_on_polynomial_tuple Y φ _ (h ▸ omega_mem_image_subalgebra Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem alg_hom_on_polynomial (q : P.L[X]) : alg_hom_from_evaluation Y φ ⟨_, aeval_t_in_adjoin_t Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← eval_single_eq_aeval 𝓑 φ q, ← alg_hom_on_polynomial_tuple Y φ _ ((eval_single_eq_aeval 𝓑 Y.y q).symm ▸ aeval_t_in_adjoin_t Y q)]
  congr 1
  exact Subtype.ext (eval_single_eq_aeval 𝓑 Y.y q).symm

theorem alg_hom_uniqueness {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : image_subalgebra Y) :
    ψ (alg_hom_from_evaluation Y φ f) = alg_hom_from_evaluation Y φ' f := by
  change ψ (lifted_linear_combination 𝓑 φ _) = lifted_linear_combination 𝓑 φ' _
  simp only [lifted_linear_combination, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def valuation_apply_x (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : image_subalgebra Y →ₐ[P.L] P.L := alg_hom_from_evaluation Y (P.x p)

def taylor_expansion (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : image_subalgebra Y →ₐ[P.L] PowerSeries P.L := alg_hom_from_evaluation Y (taylor_series_derivation.taylor_ring_hom 𝓑.D (P.x p))

theorem constant_coeff_of_power_series_map (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : image_subalgebra Y) :
    PowerSeries.constantCoeff (taylor_expansion Y p f) = valuation_apply_x Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact alg_hom_uniqueness Y (taylor_series_derivation.taylor_ring_hom 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [taylor_series_derivation.alg_hom_power_series_eval_apply, taylor_series_derivation.artin_exponential_series]) f

end alg_hom_evaluation
end valuation_height_bounds_4.heights_valuations_kahler
