import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework_2.height_bound_framework
open MvPolynomial

namespace dehomogenize_preserves_ring_structure

theorem shear_multiplicative {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    shear_map j (a * b) = shear_map j a * shear_map j b := by
  unfold shear_map
  exact map_mul _ a b

theorem dehomogenize_preserves_divisibility {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    shear_map j a ∣ shear_map j b := by
  unfold shear_map
  exact map_dvd _ h

theorem dehomogenize_preserves_units {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (shear_map j a) := by
  unfold shear_map
  exact h.map _

end dehomogenize_preserves_ring_structure

open dehomogenize_preserves_ring_structure in
theorem main_result_121 : dehomogenize_preserves_ring_structure := by
  intro hA K _ j G hG x hx
  have hinv : shear_map j (shear_map (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_rk_apply : shear_map (-j) (shear_map j G) = G := (hA K j G).2.2.2.2
  have hd : shear_map (-j) x * shear_map (-j) x ∣ G := by
    rw [← shear_multiplicative, ← h_rk_apply]
    exact dehomogenize_preserves_divisibility (-j) hx
  rw [← hinv]
  exact dehomogenize_preserves_units j (hG _ hd)

end bounded_height_framework_2.height_bound_framework
