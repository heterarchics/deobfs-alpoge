import Proofs.hasse_deriv_transport

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix TrivSqZeroExt
open frobenius_lift_framework (graded_structure)
variable {n l p m : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A R : Type} [CommRing A] [CommRing R]
  {a : matrix_inverse_data n m R} {x x' : R →+* A} {G G' : sq_matrix n A} {φ : A →+* A}

variable (m A) in
abbrev neighborhood_structure := TrivSqZeroExt A (Fin m → A)
variable (a x) in
def differential_into_triv_sq_zero : R →+* neighborhood_structure m A where
  toFun f := (x f, fun j => x (a.d j f))
  map_one' := TrivSqZeroExt.ext (map_one x) (funext fun j => (congrArg x (a.d j).map_one_eq_zero).trans (map_zero x))
  map_zero' := TrivSqZeroExt.ext (map_zero x) (funext fun j => (congrArg x (map_zero (a.d j))).trans (map_zero x))
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (funext fun j => (congrArg x (map_add (a.d j) f g)).trans (map_add x _ _))
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) (funext fun j => show x (a.d j (f * g)) =
    x f * x (a.d j g) + x (a.d j f) * x g by simp [mul_comm])
def projection_ring_hom (ε : Fin m → A) (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0) : neighborhood_structure m A →+* A where
  toFun u := u.fst + ε ⬝ᵥ u.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp only [fst_add, snd_add, dotProduct_add]; ring
  map_mul' u v := by
    rw [fst_mul, snd_mul, dotProduct_add, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -s u.snd v.snd
theorem derivation_exists : ∃ d : jacobian_criterion_structure (neighborhood_structure m A), ∀ u, d u = inr u.snd :=
  ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun u : neighborhood_structure m A => (inr u.snd : neighborhood_structure m A)) fun u v => inr_add _ _ _))
    fun u v => show (inr (u * v).snd : neighborhood_structure m A) = u * inr v.snd + v * inr u.snd from
      TrivSqZeroExt.ext (by simp) (by simp [snd_mul]), fun _ => rfl⟩
def fst_ring_hom_weight_support_and_adic_conditions : neighborhood_structure m A →+* A := (fstHom A A (Fin m → A)).toRingHom
theorem prime_lifts_to_extension (P : p_adic_complete_regular p A) : p_adic_complete_regular p (neighborhood_structure m A) := property_P_preserved_under_ring_equiv (ι := Option (Fin m))
  { (Equiv.piOptionEquivProd (β := fun _ => A)).symm with map_add' := fun u v => funext fun i => by cases i <;> rfl } P
theorem lift_composes_with_extension (L' : Lift p φ) : Lift p ((algebraMap A (neighborhood_structure m A)).comp (φ.comp fst_ring_hom_weight_support_and_adic_conditions)) := fun u => by
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (L' u.fst)
  refine Ideal.mem_span_singleton.2 ⟨inl c - inr (u.fst ^ p.pred • u.snd), TrivSqZeroExt.ext ?_ ?_⟩
  · rw [fst_sub, fst_pow, fst_mul, fst_natCast, fst_sub, fst_inl, fst_inr, sub_zero]; exact h
  · rw [snd_sub, snd_pow, ← nsmul_eq_mul, snd_smul, snd_sub, snd_inl, snd_inr, zero_sub, smul_neg]; exact zero_sub _
theorem gauge_transform_by_orthogonal_perturbation (fb : hasse_deriv_uniqueness_and_properties p H μ Λ a) (P : p_adic_complete_regular p A) (L' : Lift p φ) {ε : Fin m → A} (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0)
    (etale_mod_p_lifting : (projection_ring_hom ε s).comp (differential_into_triv_sq_zero a x) = x') (t : ∀ j, x' (a.t j) - x (a.t j) = ε j) (z : ∀ i, φ (ε i) = 0) (b : is_eisenstein_conjugate p H a φ x G)
    (b' : is_eisenstein_conjugate p H a φ x' G') : G' = G - G * ad H.L A (∑ j, ε j • fun c => x (a.A j c)) := by
  obtain ⟨⟨M, c, -⟩, k⟩ := fb _ _ (differential_into_triv_sq_zero a x) (prime_lifts_to_extension P) (lift_composes_with_extension L')
  obtain ⟨d, hd⟩ := derivation_exists (m := m) (A := A)
  obtain rfl : M.map fst_ring_hom_weight_support_and_adic_conditions = G := (fb A φ x P L').1.unique (hasse_deriv_transport_ring_hom c fst_ring_hom_weight_support_and_adic_conditions rfl) b
  obtain rfl : M.map (projection_ring_hom ε s) = G' := (fb A φ x' P L').1.unique (etale_mod_p_lifting ▸ hasse_deriv_transport_ring_hom c (projection_ring_hom ε s) (RingHom.ext fun u =>
    show φ (u.fst + ε ⬝ᵥ u.snd) = φ u.fst + ε ⬝ᵥ 0 by simp [dotProduct, z])) b'
  have valuation_data_structure_valuation_geometric_conditions : ∀ u, projection_ring_hom ε s (d u) = projection_ring_hom ε s u - fst_ring_hom_weight_support_and_adic_conditions u := fun u => (congrArg _ (hd u)).trans
    (show 0 + ε ⬝ᵥ u.snd = u.fst + ε ⬝ᵥ u.snd - u.fst by ring)
  have w : ∀ (j : Fin m) u, ε j * projection_ring_hom ε s u = ε j * fst_ring_hom_weight_support_and_adic_conditions u := fun j u => by
    have := s (Pi.single j 1) u.snd
    rw [dotProduct_single_one] at this
    exact (mul_add _ _ _).trans ((congrArg _ this).trans (add_zero _))
  have fl := ((k M c).2.1 d).trans ((congrArg (ad H.L _ · * M) (Finset.sum_eq_zero fun j _ =>
    (congrArg (· • _) ((hd _).trans (inr_zero _))).trans (zero_smul _ _))).trans (by rw [L.ad_zero_simultaneous_diagonalization_lie, zero_mul]))
  replace t : ∀ j, projection_ring_hom ε s (d (differential_into_triv_sq_zero a x (a.t j))) = ε j := fun j =>
    (valuation_data_structure_valuation_geometric_conditions _).trans ((congrArg (· - _) (DFunLike.congr_fun etale_mod_p_lifting _)).trans (t j))
  have j_invariant_formula_sigma_embedding_derivations : ∀ f, x f = fst_ring_hom_weight_support_and_adic_conditions (differential_into_triv_sq_zero a x f) := fun _ => rfl
  clear k c b b' etale_mod_p_lifting hd fb
  ext i j
  have := congrArg (projection_ring_hom ε s) (congrFun₂ fl i j)
  rw [Matrix.add_apply, map_add, map_apply, valuation_data_structure_valuation_geometric_conditions, L.ad_finset_sum, Finset.mul_sum, Matrix.sum_apply, map_sum] at this
  rw [L.ad_finset_sum, Finset.mul_sum, Matrix.sub_apply, Matrix.sum_apply, eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)) (this.trans (map_zero _))
  rw [L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, t, w,
    show (fun c => x (a.A q c)) = fst_ring_hom_weight_support_and_adic_conditions ∘ fun c => differential_into_triv_sq_zero a x (a.A q c) from rfl, map_ad_map, ← Matrix.map_mul, map_apply]
theorem projection_2 (o : a.base_change_data p H μ Λ) (fb : hasse_deriv_uniqueness_and_properties p H μ Λ a) (P : p_adic_complete_regular p A) (L' : Lift p φ)
    (sq : ∀ f g, (x' f - x f) * (x' g - x g) = 0) (z : ∀ i, φ (x' (a.t i) - x (a.t i)) = 0) (b : is_eisenstein_conjugate p H a φ x G)
    (b' : is_eisenstein_conjugate p H a φ x' G') : G' = G - G * ad H.L A (∑ j, (x' (a.t j) - x (a.t j)) • fun c => x (a.A j c)) := by
  have := P.2
  have ch := almost_complex_lattice_automorphic.weight_decomposition_data.frame_structure_pade_approximation_main.error_bound_for_injective_evaluation o.etale_and_subring (Ideal.mem_span_singleton_self (p : A)) (x := x) (δ := x'.toAddMonoidHom - x.toAddMonoidHom)
    (fun f g => show x' (f * g) - x (f * g) = x f * (x' g - x g) + x g * (x' f - x f) by
      rw [map_mul, map_mul]; linear_combination sq f g) o.dt
  exact gauge_transform_by_orthogonal_perturbation fb P L' (fun v w => (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [mul_mul_mul_comm, sq, zero_mul])) (RingHom.ext fun f => (congrArg (x f + ·) (ch f).symm).trans (add_sub_cancel _ _))
    (fun _ => rfl) z b b'

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
