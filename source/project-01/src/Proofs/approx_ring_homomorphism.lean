import Proofs.bounded_coeff_dependence

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
open MvPolynomial Set derivation_frame_existence.primcodable_structure
open Filter hiding map

variable {α K Ω : Type} [Field K] [Field Ω] {l : Filter α} {ψ : α → K → Ω}

variable (l ψ) in
structure ring_hom_approx : Prop where
  int : ∀ n : ℤ, ∀ᶠ a in l, ψ a n = n
  add : ∀ x y, ∀ᶠ a in l, ψ a (x + y) = ψ a x + ψ a y
  mul : ∀ x y, ∀ᶠ a in l, ψ a (x * y) = ψ a x * ψ a y

theorem exists_approx_ring_hom [CharZero K] [CharZero Ω] (h : ∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) :
    ∃ ψ : Finset K → K → Ω, ring_hom_approx atTop ψ := by
  classical
  have m (x : K) : ∀ᶠ S : Finset K in atTop, x ∈ Algebra.adjoin ℚ (S : Set K) :=
    (eventually_ge_atTop {x}).mono fun _ p => Algebra.subset_adjoin (p (Finset.mem_singleton_self x))
  refine ⟨fun S x => if p : x ∈ Algebra.adjoin ℚ (S : Set K) then (h S).some ⟨x, p⟩ else 0, fun n => .of_forall fun S => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [dif_pos (intCast_mem _ n)]
    exact map_intCast (h S).some n
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (add_mem p q), ← map_add]
    rfl
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (mul_mem p q), ← map_mul]
    rfl

theorem aeval_matrix_det {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    aeval (fun p : n × n => M p.1 p.2) (Matrix.mvPolynomialX n n ℤ).det = M.det := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]

theorem bounded_degree_polys_finite (ι : Type) [Fintype ι] (b : ℕ) : {P : MvPolynomial ι ℤ | galois_setting b P}.Finite :=
  ((Finite.pi' fun _ : Fin b → Option ι => finite_Icc (-b : ℤ) b).image over_implies).subset fun _ ⟨a, p, e⟩ =>
    ⟨a, fun w => by have := p w; constructor <;> omega, e.symm⟩

namespace ring_hom_approx
variable (h : ring_hom_approx l ψ) {ι κ : Type}
include h

theorem zero_2 : ∀ᶠ a in l, ψ a 0 = 0 := by simpa using h.int 0
theorem one_2 : ∀ᶠ a in l, ψ a 1 = 1 := by simpa using h.int 1

theorem map_aeval_2 (y : ι → K) (P : MvPolynomial ι ℤ) : ∀ᶠ a in l, ψ a (aeval y P) = aeval (fun i => ψ a (y i)) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using h.int n
  | add p q hp hq => filter_upwards [hp, hq, h.add (aeval y p) (aeval y q)] with a s t u using by rw [map_add, map_add, u, s, t]
  | mul_X p i hp => filter_upwards [hp, h.mul (aeval y p) (y i)] with a s u using by rw [map_mul, map_mul, aeval_X, aeval_X, u, s]

theorem map_ne_zero_2 {x : K} (n : x ≠ 0) : ∀ᶠ a in l, ψ a x ≠ 0 := by
  filter_upwards [h.one_2, h.mul x x⁻¹] with a s t using left_ne_zero_of_mul_eq_one (by rw [← t, mul_inv_cancel₀ n, s])

theorem inv_2 (x : K) : ∀ᶠ a in l, ψ a x⁻¹ = (ψ a x)⁻¹ := by
  by_cases n : x = 0
  · exact h.zero_2.mono fun a s => by rw [n, inv_zero, s, inv_zero]
  · filter_upwards [h.one_2, h.mul x x⁻¹] with a s t using eq_inv_of_mul_eq_one_right (by rw [← t, mul_inv_cancel₀ n, s])

theorem map_div_2 (x y : K) : ∀ᶠ a in l, ψ a (x / y) = ψ a x / ψ a y := by
  filter_upwards [h.inv_2 y, h.mul x y⁻¹] with a s t using by rw [div_eq_mul_inv, div_eq_mul_inv, t, s]

theorem pow (x : K) (n : ℕ) : ∀ᶠ a in l, ψ a (x ^ n) = ψ a x ^ n := by simpa using h.map_aeval_2 (fun _ : Unit => x) (X () ^ n)

theorem to_matrix {p : ℕ} (u : Fin p → K) (v : Fin p → Fin p → K) :
    ∀ᶠ a in l, ψ a (to_matrix u v) = to_matrix (fun i => ψ a (u i)) fun i j => ψ a (v i j) := by
  filter_upwards [h.map_aeval_2 (fun s : Fin p × Fin p => v s.1 s.2 / u s.2) (Matrix.mvPolynomialX _ _ ℤ).det,
    eventually_all.2 fun s : Fin p × Fin p => h.map_div_2 (v s.1 s.2) (u s.2)] with a s t
  rw [funext t] at s
  exact (congrArg _ (aeval_matrix_det _).symm).trans (s.trans (aeval_matrix_det (Matrix.of fun i j => ψ a (v i j) / ψ a (u j))))

theorem sigma_tendsto_at_top {p : ℕ} (s : K) (τ u : Fin p → K) (ξ : K) (k) :
    ∀ᶠ a in l, ψ a (sigma_tendsto_at_top s τ u ξ k) = sigma_tendsto_at_top (ψ a s) (fun i => ψ a (τ i)) (fun i => ψ a (u i)) (ψ a ξ) k := by
  rcases k with (_ | i) | _ | i | i
  · exact .of_forall fun a => (congrArg _ (div_one s)).trans (div_one _).symm
  exacts [h.map_div_2 _ _, h.inv_2 _, .of_forall fun _ => rfl, h.inv_2 _]

variable [Fintype ι] {b : ℕ} {y : ι → K}

theorem image_of_e_as_finset (f : independent_pair_structure b y) : ∀ᶠ a in l, independent_pair_structure b fun i => ψ a (y i) := by
  refine (eventually_all_finite (bounded_degree_polys_finite ι b)).2 fun P w => ?_
  by_cases z : P = 0
  · exact .of_forall fun _ _ => z
  · filter_upwards [h.map_ne_zero_2 (mt (f P w) z), h.map_aeval_2 y P] with a s t u using (s (t.trans u)).elim

theorem exists_root_extending_independent_tuple {u : K} {v : ι → K} (r : local_solution_data_group_action_analytic_solution b y u v) : ∀ᶠ a in l, local_solution_data_group_action_analytic_solution b (fun i => ψ a (y i)) (ψ a u) fun i => ψ a (v i) := by
  obtain ⟨R, w, r1, r2, real_inequality_convexity⟩ := r
  have e (Q : MvPolynomial (Option ι) ℤ) : ∀ᶠ a in l, ψ a (aeval (fun o : Option ι => o.elim u y) Q) =
      aeval (fun o : Option ι => o.elim (ψ a u) fun i => ψ a (y i)) Q :=
    (h.map_aeval_2 _ Q).mono fun a s => s.trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
  filter_upwards [e R, eventually_all.2 fun o => e (pderiv o R), h.zero_2, h.map_ne_zero_2 r2,
    eventually_all.2 fun i => (h.add (aeval (fun o : Option ι => o.elim u y) (pderiv (some i) R))
      (v i * aeval (fun o : Option ι => o.elim u y) (pderiv none R))).and (h.mul (v i) (aeval (fun o : Option ι => o.elim u y) (pderiv none R)))]
    with a s t z n q
  exact ⟨R, w, by rw [← s, r1, z], t none ▸ n, fun i => by rw [← t, ← t, ← (q i).2, ← (q i).1, real_inequality_convexity, z]⟩

theorem val_compatibility [Finite κ] {c : ℕ} {g g' : Fin c → κ → K} (r : auxiliary_structure_for_height_bound b y g g') :
    ∀ᶠ a in l, auxiliary_structure_for_height_bound b (fun i => ψ a (y i)) (fun j k => ψ a (g j k)) fun j k => ψ a (g' j k) := by
  refine eventually_all.2 fun k => ?_
  obtain ⟨N, n1, real_combined_power_bound, Q, q, e⟩ := r k
  choose P w hP using q
  filter_upwards [eventually_all.2 fun j => h.map_aeval_2 (Sum.elim y (Sum.elim (fun j => g j (k j)) fun j => g' j (k j))) (P j), h.int N,
    h.map_aeval_2 (Sum.elim (fun j => g j (k j)) Q) (∑ j, X (.inl j) * X (.inr j))] with a s t u
  refine ⟨N, n1, real_combined_power_bound, fun j => ψ a (Q j), fun j => ⟨P j, w j, ?_⟩, ?_⟩
  · beta_reduce
    rw [← hP, s]
    exact congrArg (aeval · (P j)) (funext fun o => by rcases o with _ | _ | _ <;> rfl)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Int.cast_natCast] at t u
    rw [← t, ← u, e]
end ring_hom_approx

end transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
