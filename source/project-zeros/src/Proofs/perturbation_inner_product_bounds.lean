module
public import Proofs.extension_data_structure

@[expose] public section

noncomputable section
namespace spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry
open entropy_decomposition_determinant normed_smul_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem symmetric_approximation_perturbation_bounds (x y : X) : inner_product_form x y = inner_product_form y x := by
  unfold inner_product_form; rw [dist_comm]; ring

theorem sq_diff_bound_by_product {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem perturbation_bound_approximation_perturbation_bounds {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    inner_product_form x y - δ * (norm_from_origin x + 2 * norm_from_origin y + δ) ≤ inner_product_form x y' := by
  have hn : |norm_from_origin y - norm_from_origin y'| ≤ δ := by
    unfold norm_from_origin; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ norm_from_origin x := dist_nonneg
  have hy : 0 ≤ norm_from_origin y := dist_nonneg
  have h1 := sq_diff_bound_by_product hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := sq_diff_bound_by_product (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ norm_from_origin x + norm_from_origin y := by
    unfold norm_from_origin; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (norm_from_origin x + norm_from_origin y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold inner_product_form
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold norm_from_origin at e1 e2 ⊢
  nlinarith [e1, e2]

theorem perturbation_bound_x {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    inner_product_form x y - δ * (norm_from_origin y + 2 * norm_from_origin x + δ) ≤ inner_product_form x' y := by
  rw [symmetric_approximation_perturbation_bounds x y, symmetric_approximation_perturbation_bounds x' y]; exact perturbation_bound_approximation_perturbation_bounds h

theorem perturbation_bound_both {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ inner_product_form Φ' y') :
    G - ε - δ₂ * (norm_from_origin Φ' + 2 * norm_from_origin y' + δ₂) - δ₁ * (norm_from_origin y + 2 * norm_from_origin Φ' + δ₁) ≤ inner_product_form Φ y := by
  have a := perturbation_bound_approximation_perturbation_bounds (x := Φ') h₂
  have b := perturbation_bound_x (y := y) h₁
  linarith

end spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry

end
