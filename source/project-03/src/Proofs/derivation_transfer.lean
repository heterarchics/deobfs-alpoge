module
public import Proofs.determinant_transfer_identity

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting

public theorem derivation_transfer_property_public : derivation_transfer_property := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ℓ hℓ
  have house_pow_le_pow_house : ∀ a (x : K), 𝒟.field a (x ^ p) = 0 := fun a x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have h_finset_poly_bound : ∀ b c c', 𝒟.red (ℓ b c) ^ p - 𝒟.red (ℓ b c') ^ p ∈ 𝒟.overlap c c' :=
    fun b c c' => by rw [← sub_pow_char]; exact pow_mem (hℓ b c c') p
  choose z hz using fun b => 𝒟.cech (fun c => 𝒟.red (ℓ b c) ^ p) (h_finset_poly_bound b)
  have hχ : ∀ b, (fun b' => -𝒟.field b' (z b)) ∈ 𝒟.triple_from_pair := fun b =>
    Submodule.mem_pi.2 fun b' _ c => by
      have h := 𝒟.field_preserves_pole_bound b' c (hz b c)
      rwa [map_sub, house_pow_le_pow_house, zero_sub] at h
  refine ⟨fun b => ⟨_, hχ b⟩, fun D v d d_le_b hdmem hd => ?_⟩
  set t : Fin g → K := fun a => ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * z b with ht
  have h_sum_eq_9 : p_derivative_structure p 𝒟.red (algebraMap R K 0) fun u =>
      𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.derivation_family a u) ^ p := by
    have h := (derivation_pow_char 𝒟.red (d 𝒟.origin)).sub_2 (p_derivative_structure.finsum_x Finset.univ t
      (fun _ => 0) (fun a u => 𝒟.red (𝒟.derivation_family a u) ^ p)
      fun a _ => derivation_pow_char 𝒟.red (𝒟.derivation_family a))
    rwa [show (0 : K) - ∑ a, t a * 0 = algebraMap R K 0 by simp] at h
  have hrep : ∀ c u, 𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.derivation_family a u) ^ p =
      𝒟.red (d c u) ^ p + ∑ a, ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p *
        (𝒟.red (ℓ b c) ^ p - z b) * 𝒟.red (𝒟.derivation_family a u) ^ p := fun c u => by
    have h1 : 𝒟.red (d 𝒟.origin u) = 𝒟.red (d c u) + ∑ a, ∑ b,
        algebraMap R K (𝒟.base (v a b)) * 𝒟.red (ℓ b c) * 𝒟.red (𝒟.derivation_family a u) := by
      rw [hd c u]
      simp [map_sum, Algebra.smul_def, 𝒟.residue_map_coe_eq_residue, mul_assoc]
    rw [h1, add_pow_char, sum_pow_char]
    simp only [sum_pow_char, mul_pow, ht, Finset.sum_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    ring_nf
  refine ⟨_, ⟨h_sum_eq_9, fun x => ?_, fun c u hu => ?_⟩, fun u b' => ?_⟩
  · simp [d_le_b, 𝒟.residue_map_coe_eq_residue, Fact.out (p := p.Prime) |>.ne_zero]
  · rw [hrep c u, mul_add, Finset.mul_sum]
    have hF : ∀ a, 𝒟.red (𝒟.derivation_family a u) ∈ 𝒟.adjoin_subalgebra c := fun a => by
      rw [← 𝒟.field_red_commutes]; exact 𝒟.field_preserves_product a c _ (𝒟.red_in_teichmuller_prod c u hu)
    refine add_mem (mul_mem (pow_mem (𝒟.in_O c) _)
      (pow_mem (𝒟.red_in_teichmuller_prod c _ (hdmem c u hu)) _)) (sum_mem fun a _ => ?_)
    rw [Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [show ∀ w y q : K, 𝒟.pole c ^ n * (w * y * q) = w * (𝒟.pole c ^ n * y) * q by
      intros; ring]
    exact mul_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (hz b c))
      (pow_mem (hF a) _)
  · have h1 : ∀ a, 𝒟.field b' (t a) =
        ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * 𝒟.field b' (z b) := fun a => by
      simp only [ht, map_sum, Derivation.leibniz, house_pow_le_pow_house, smul_eq_mul, mul_zero, add_zero]
    clear h_sum_eq_9 hrep h_finset_poly_bound hℓ hz hdmem hd d_le_b
    simp only [map_zero, zero_mul, zero_add, map_sub, map_sum, Derivation.leibniz, house_pow_le_pow_house,
      smul_eq_mul, mul_zero, h1, 𝒟.field_red_commutes, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_pow, mul_neg,
      Finset.sum_neg_distrib, zero_sub, add_zero, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
