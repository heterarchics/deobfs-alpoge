import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

namespace dehomogenize_preserves_ring_structure

theorem shear_multiplicative {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    apply_equiv_x j (a * b) = apply_equiv_x j a * apply_equiv_x j b := by
  unfold apply_equiv_x
  exact map_mul _ a b

theorem dehomogenize_preserves_divisibility {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    apply_equiv_x j a ∣ apply_equiv_x j b := by
  unfold apply_equiv_x
  exact map_dvd _ h

theorem dehomogenize_preserves_units {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (apply_equiv_x j a) := by
  unfold apply_equiv_x
  exact h.map _

end dehomogenize_preserves_ring_structure

open dehomogenize_preserves_ring_structure in
theorem main_result_66 : dehomogenize_preserves_ring_structure := by
  intro hA K _ j G hG x hx
  have hinv : apply_equiv_x j (apply_equiv_x (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_rk_apply : apply_equiv_x (-j) (apply_equiv_x j G) = G := (hA K j G).2.2.2.2
  have hd : apply_equiv_x (-j) x * apply_equiv_x (-j) x ∣ G := by
    rw [← shear_multiplicative, ← h_rk_apply]
    exact dehomogenize_preserves_divisibility (-j) hx
  rw [← hinv]
  exact dehomogenize_preserves_units j (hG _ hd)

end bounded_height_framework.height_bound_framework
