import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

namespace dehomogenize_preserves_ring_structure

theorem shear_multiplicative {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    eval_succ_poly j (a * b) = eval_succ_poly j a * eval_succ_poly j b := by
  unfold eval_succ_poly
  exact map_mul _ a b

theorem dehomogenize_preserves_divisibility {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    eval_succ_poly j a ∣ eval_succ_poly j b := by
  unfold eval_succ_poly
  exact map_dvd _ h

theorem dehomogenize_preserves_units {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (eval_succ_poly j a) := by
  unfold eval_succ_poly
  exact h.map _

end dehomogenize_preserves_ring_structure

open dehomogenize_preserves_ring_structure in
theorem main_result_101 : dehomogenize_preserves_ring_structure := by
  intro hA K _ j G hG x hx
  have hinv : eval_succ_poly j (eval_succ_poly (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_rk_apply : eval_succ_poly (-j) (eval_succ_poly j G) = G := (hA K j G).2.2.2.2
  have hd : eval_succ_poly (-j) x * eval_succ_poly (-j) x ∣ G := by
    rw [← shear_multiplicative, ← h_rk_apply]
    exact dehomogenize_preserves_divisibility (-j) hx
  rw [← hinv]
  exact dehomogenize_preserves_units j (hG _ hd)

end bounded_height_framework.height_bound_framework
