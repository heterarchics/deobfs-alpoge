import Proofs.ideal_saturation_main_2
import Proofs.coeff_map_ring_hom_ideal
set_option autoImplicit false

theorem ideal_saturation_main_theorems.field_extension_ideal_axioms_hold : ideal_saturation_main_theorems.field_extension_ideal_axioms := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => ideal_saturation_main_theorems.coeff_map_ideal_image.alg_indep_elim h) Ideal.le_comap_map, le_antisymm (fun g h => ideal_saturation_main_theorems.coeff_map_ideal_image.lift_2 fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => ideal_saturation_main_theorems.coeff_map_ideal_image.polynomial_hom_rename_and_bind p (g i), fun i => ideal_saturation_main_theorems.coeff_map_ideal_image.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ideal_saturation_main_theorems.coeff_map_ideal_image.sigma_fst_U, ideal_saturation_main_theorems.coeff_map_ideal_image.power_sum_product_bound]
    exact ideal_saturation_main_theorems.coeff_map_ideal_image.mem_2 p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ideal_saturation_main_theorems.coeff_map_ideal_image.power_sum_product_bound (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [ideal_saturation_main_theorems.coeff_map_ideal_image.coeff_map_sum, ideal_saturation_main_theorems.coeff_map_ideal_image.sigma_fst_U] using ideal_saturation_main_theorems.coeff_map_ideal_image.mem_2 p (h j)
