import Proofs.symplectic_block_matrix_3

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.galois_gl_finite_fiber
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def ev (T : triplet_structure G) : matrix_over G ℂ →ₗ[ℂ] triplet_structure G where
  toFun A := tau_matrix T * A * extract_row_from_torus T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem eq_map_ev (𝔩 : Lie G) (T : triplet_structure G) : idempotent_trace_decomposition 𝔩 T = (cons_bit 𝔩).map (ev T) := by
  rw [cons_bit, Submodule.map_span, Set.image_image]; rfl

theorem lie_algebra_galois_descent {𝔩 : Lie G} {A : matrix_over G ℚ} (h : A ∈ 𝔩) : toC A ∈ cons_bit 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem commutator_closure_submodule {𝔩 : Lie G} {U : Submodule ℂ (matrix_over G ℂ)} {X : matrix_over G ℂ} (h : ∀ A ∈ 𝔩, X * toC A - toC A * X ∈ U)
    {Y : matrix_over G ℂ} (hY : Y ∈ cons_bit 𝔩) : X * Y - Y * X ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X))).2
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) hY

theorem lie_commutator_in_submodule {𝔩 : Lie G} {A : matrix_over G ℚ} (hA : A ∈ 𝔩) {Y : matrix_over G ℂ} (hY : Y ∈ cons_bit 𝔩) :
    toC A * Y - Y * toC A ∈ cons_bit 𝔩 := commutator_closure_submodule (fun B hB => by
  have e : toC (A * B - B * A) = toC A * toC B - toC B * toC A := by ext i j; simp [toC, mul_apply]
  exact e ▸ lie_algebra_galois_descent (𝔩.lie_mem hA hB)) hY

theorem to_c_in_submodule_implies_in_lie {𝔩 : Lie G} {A : matrix_over G ℚ} (h : toC A ∈ cons_bit 𝔩) : A ∈ 𝔩 := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have e : ∀ (z : ℂ) (B : matrix_over G ℚ), (z • toC B).map f = f z • B := fun z B => by
    ext i j
    show f (z * (B i j : ℂ)) = f z * B i j
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ Y ∈ cons_bit 𝔩, ∀ z : ℂ, (z • Y).map f ∈ 𝔩 := fun Y hY => by
    induction hY using Submodule.span_induction with
    | mem _ h => obtain ⟨B, hB, rfl⟩ := h; exact fun z => e z B ▸ 𝔩.smul_mem _ hB
    | zero => exact fun z => by rw [smul_zero, Matrix.map_zero _ (map_zero f)]; exact zero_mem _
    | add _ _ _ _ h1 h2 => exact fun z => by rw [smul_add, Matrix.map_add _ (map_add f)]; exact add_mem (h1 z) (h2 z)
    | smul a _ _ h1 => exact fun z => by rw [smul_smul]; exact h1 _
  have := key _ h 1
  rwa [e, show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, one_smul] at this

def probability_x (X A : matrix_over G ℂ) : matrix_over G ℂ :=
  I • (X * A - A * X) - (2 : ℂ)⁻¹ • (X * (X * A - A * X) - (X * A - A * X) * X)

theorem pr_maps_to_D_X {𝔩 : Lie (g + r)} {T : triplet_structure (g + r)} (h : compatible_tau_lie 𝔩 T) {Y : matrix_over (g + r) ℂ} (hY : Y ∈ cons_bit 𝔩) :
    probability_x (to_onnf_abbrev T) Y ∈ cons_bit 𝔩 :=
  sub_mem (Submodule.smul_mem _ _ (commutator_closure_submodule h.2.2 hY)) (Submodule.smul_mem _ _ (commutator_closure_submodule h.2.2 (commutator_closure_submodule h.2.2 hY)))

theorem param_matrix {T : triplet_structure G} {Q : Matrix (fin_g_coproduct G) (Fin G) ℂ} (h : (fromCols (extract_row_from_torus T) Q).det ≠ 0) {X : matrix_over G ℂ}
    (hX : X = fromCols (extract_row_from_torus T) Q * fromBlocks (I • 1) 0 0 (-I • 1) * (fromCols (extract_row_from_torus T) Q)⁻¹) :
    ∃ (U : Matrix (fin_g_coproduct G) (Fin G) ℂ) (V : Matrix (Fin G) (fin_g_coproduct G) ℂ), tau_matrix T * U = 1 ∧ V * extract_row_from_torus T = 1 ∧
      ∀ A, probability_x X A = (4 : ℂ) • (U * ev T A * V) := by
  have h1 := mul_nonsing_inv _ h.isUnit
  have h2 := nonsing_inv_mul _ h.isUnit
  rw [← fromRows_toRows (fromCols (extract_row_from_torus T) Q)⁻¹] at h1 h2 hX
  generalize (fromCols (extract_row_from_torus T) Q)⁻¹.toRows₁ = V, (fromCols (extract_row_from_torus T) Q)⁻¹.toRows₂ = W at h1 h2 hX
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at h2
  rw [fromCols_mul_fromBlocks] at hX
  rw [fromCols_mul_fromRows] at h1 hX
  have h0 : tau_matrix T * extract_row_from_torus T = 0 := by simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]
  have h3 : tau_matrix T * Q * W = tau_matrix T := by
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, h0] using congrArg (tau_matrix T * ·) h1
  obtain ⟨Z, h4⟩ : ∃ Z : triplet_structure G, tau_matrix T * Q * Z = 1 := ⟨W * fromRows (1 : triplet_structure G) (0 : triplet_structure G), by
    rw [← Matrix.mul_assoc, h3]; simp [tau_matrix, fromCols_mul_fromRows]⟩
  have h5 : Z * tau_matrix T = W := by
    rw [← h3, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul]
  refine ⟨Q * Z, V, by rw [← Matrix.mul_assoc, h4], h2.1, fun A => ?_⟩
  have reduction_coordinate_height_dichotomy : Q * Z * ev T A * V = Q * W * A * (extract_row_from_torus T * V) := by
    rw [← h5]
    show _ * (tau_matrix T * A * extract_row_from_torus T) * _ = _
    simp only [Matrix.mul_assoc]
  have h7 : extract_row_from_torus T * V * (extract_row_from_torus T * V) = extract_row_from_torus T * V := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h2.1, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at hX
  rw [reduction_coordinate_height_dichotomy]
  rw [eq_sub_of_add_eq' h1] at hX ⊢
  generalize extract_row_from_torus T * V = P at hX h7 ⊢
  have z_sub_x_ne_zero : ∀ B, P * (P * B) = P * B := fun B => by rw [← mul_assoc, h7]
  simp only [probability_x, hX, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, h7, z_sub_x_ne_zero]
  match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

theorem block_matrix_zero_identity (R : Type) [Field R] (S : neighborhood_structure r R) : submodule_of_sub 0 0 (0 : is_product_function g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [submodule_of_sub, fromBlocks_2, g_inverse_lipschitz]

theorem block_matrix_multiplication_rule (c : ℂ) (a : matrix_over g ℂ) (v : is_product_function g r ℂ) (s S : neighborhood_structure r ℂ) :
    submodule_of_sub c a v s * submodule_of_sub 0 0 0 S = -c • submodule_of_sub 0 0 0 S ∧ submodule_of_sub 0 0 0 S * submodule_of_sub c a v s = c • submodule_of_sub 0 0 0 S := by
  simp only [submodule_of_sub, fromBlocks_2, reindex_apply, submatrix_mul_equiv]
  constructor <;> ext i j <;> obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;>
    obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
    simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]

theorem cartan_image_continuous {T : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) : ContinuousAt to_onnf_abbrev T := by
  have h0 : ∀ a b, Continuous fun T : triplet_structure (g + r) => extract_row_from_torus T a b := by
    rintro (a | a) b
    exacts [continuous_id.matrix_elem a b, continuous_const]
  have h1 : Continuous (lifted_char_poly_eval : triplet_structure (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact h0 a b
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) b <;> simp only [lifted_char_poly_eval, fromCols_apply_inr, of_apply,
        Fin.addCases_left, Fin.addCases_right]
      exacts [(h0 _ _).star, continuous_const]
  exact (h1.continuousAt.mul continuousAt_const).mul ((continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)).comp h1.continuousAt)

theorem orbit_topology_from_conjugation_stabilizer_chart (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (chart_existence_3 : chart_existence_theta_series_lie_algebra) : orbit_topology_axioms := by
  intro g r 𝔩 T h
  obtain ⟨D, Φ, Ξ, C⟩ := chart_existence_3 g r 𝔩 T h
  obtain ⟨U, V, hU, hV, hp⟩ := param_matrix (galois_division_valuation g r T h.1).1 (X := to_onnf_abbrev T) rfl
  refine ⟨⟨h.1, by simp⟩, fun T' h' => ⟨⟨h'.1, h.2.1, fun A hA => ?_⟩, Set.ext fun T'' => and_congr_right fun _ =>
    ⟨fun e => by simpa using add_mem e h'.2, fun e => by simpa using sub_mem e h'.2⟩, ?_⟩,
    fun T' h1 h2 => ⟨h1, ?_⟩, fun 𝔨 hk => ?_, fun S hS => to_c_in_submodule_implies_in_lie ?_⟩
  · convert sub_mem (h.2.2 A hA) (lie_commutator_in_submodule hA h'.2) using 1
    noncomm_ring
  · obtain ⟨w, hw, rfl⟩ := C.op.2.2.2.2.superset h'
    let f : (Fin (product_height 𝔩 T) → ℂ) →ₗ[ℂ] triplet_structure (g + r) := (fderiv ℂ (fun w i j => Φ w i j) w).toLinearMap
    have e : idempotent_trace_decomposition 𝔩 (Φ w) = LinearMap.range f :=
      Submodule.ext fun Δ => ((C.tan w hw).2 Δ).trans (exists_congr fun _ => eq_comm)
    show Module.finrank ℂ (idempotent_trace_decomposition 𝔩 (Φ w)) = _
    rw [e, LinearMap.finrank_range_of_inj (f := f) (C.tan w hw).1, Module.finrank_fin_fun]
  · exact (cons_bit 𝔩).closed_of_finiteDimensional.closure_subset
      (((cartan_image_continuous (galois_division_valuation g r T' h1).1).sub continuousAt_const).continuousWithinAt.mem_closure h2 fun _ e => e.2)
  · have e1 : cons_bit (𝔩 ⊓ 𝔨) = cons_bit 𝔩 ⊓ cons_bit 𝔨 := by rw [← sInf_pair, (transfer_integral_closure g r).1, iInf_pair]
    have e2 : idempotent_trace_decomposition (𝔩 ⊓ 𝔨) T = idempotent_trace_decomposition 𝔩 T ⊓ idempotent_trace_decomposition 𝔨    T := by
      simp only [eq_map_ev, e1]
      refine le_antisymm (Submodule.map_inf_le               _) ?_
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
      refine ⟨(4 : ℂ)⁻¹ • probability_x (to_onnf_abbrev T) a, Submodule.smul_mem _ _ ⟨pr_maps_to_D_X h ha, by rw [hp, ← e, ← hp]; exact pr_maps_to_D_X hk hb⟩, ?_⟩
      rw [hp, inv_smul_smul₀ (by norm_num : (4               : ℂ) ≠ 0)]
      show tau_matrix T * (_ : matrix_over (g + r) ℂ) * extract_row_from_torus T   = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,            hU, Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨h.1, fun A hA => h.2.1 A hA.1, fun              A hA => e1.ge ⟨h.2.2 A hA.1, hk.2.2 A hA.2⟩⟩,
      Set.ext fun T' => ⟨fun a => ⟨⟨a.1, (e1.le              a.2).1⟩, a.1, (e1.le a.2).2⟩, fun a => ⟨a.1.1, e1.ge ⟨a.1.2, a.2.2⟩⟩⟩,
      e2, ?_, fun hn => ?_⟩
    · obtain ⟨W, a1, a2, -⟩ := C.sub 𝔨 hk
      rw [← a1, ← C.op.2.2.2.2]
      refine ⟨fun a => ?_, fun a => ?_⟩
      · rw [W.eq_top_of_nonempty_interior' ⟨0,               mem_interior.2 ⟨D, fun w hw => (a2 w hw).1 (a ⟨w, hw, rfl⟩), C.op.1,
          C.op.2.2.1⟩⟩, finrank_top, Module.finrank_fin_fun]
      · rintro _ ⟨w, hw, rfl⟩
        rw [a2 w hw, Submodule.eq_top_of_finrank_eq          (W.finrank_le.antisymm ((Module.finrank_fin_fun ℂ).trans_le a))]
        trivial
    · let 𝔪 : Lie (g + r) := { 𝔩.toSubmodule ⊔               𝔨.toSubmodule with
        lie_mem' := fun {x y} hx hy => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1  hx
          obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1  hy
          refine Submodule.mem_sup.2 ⟨_, add_mem             (add_mem (𝔩.lie_mem ha hc) ((𝔩.mem_normalizer_iff' d).1 (hn hd) a ha))
            ((𝔩.mem_normalizer_iff b).1 (hn hb)              c hc), _, 𝔨.lie_mem hb hd, ?_⟩
          rw [add_lie, lie_add, lie_add, add_assoc]          }
      have g_inverse_lipschitz : cons_bit (𝔩 ⊔ 𝔨) = cons_bit 𝔩 ⊔ cons_bit 𝔨 := by
        refine le_antisymm (Submodule.span_le.2              ?_) (sup_le (Submodule.span_mono (Set.image_mono
          (le_sup_left : 𝔩 ≤ 𝔩 ⊔ 𝔨))) (Submodule.span_mono   (Set.image_mono (le_sup_right : 𝔨 ≤ 𝔩 ⊔ 𝔨))))
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1    ((sup_le (fun _ => Submodule.mem_sup_left)
          (fun _ => Submodule.mem_sup_right) :               𝔩 ⊔ 𝔨 ≤ 𝔪) hA)
        exact Submodule.mem_sup.2 ⟨_, lie_algebra_galois_descent ha,            _, lie_algebra_galois_descent hb, by ext i j; simp [toC]⟩
      obtain ⟨𝔭, hP, -⟩ := (transfer_integral_closure g r).2.1
      refine ⟨⟨h.1, fun A hA => (hP A).1 ((sup_le            (fun B hB => (hP B).2 (h.2.1 B hB))
        (fun B hB => (hP B).2 (hk.2.1 B hB)) :               𝔩 ⊔ 𝔨 ≤ 𝔭) hA), fun A hA => ?_⟩, ?_⟩
      · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1      (g_inverse_lipschitz.le (lie_algebra_galois_descent hA))
        exact g_inverse_lipschitz.ge (Submodule.mem_sup.2 ⟨_, commutator_closure_submodule    h.2.2 ha, _, commutator_closure_submodule hk.2.2 hb, by rw [← e]; noncomm_ring⟩)
      · show Module.finrank ℂ (idempotent_trace_decomposition _ T) + Module.finrank ℂ (idempotent_trace_decomposition _ T) = _
        rw [e2, eq_map_ev, g_inverse_lipschitz, Submodule.map_sup,         ← eq_map_ev, ← eq_map_ev]
        exact Submodule.finrank_sup_add_finrank_inf_eq       _ _
  · obtain ⟨a, ha, e⟩ := (eq_map_ev 𝔩 T).le hS
    have e1 : toC (submodule_of_sub 0 0 (0 : is_product_function g r ℚ) S) = submodule_of_sub 0 0 0 (real_cast_bound_at_level (map_to_real_x S)) := by
      rw [block_matrix_zero_identity, block_matrix_zero_identity]
      ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [toC, real_cast_bound_at_level, map_to_real_x]
    have e2 : ev T (submodule_of_sub 0 0 0 (real_cast_bound_at_level (map_to_real_x S))) = corner_pair g (real_cast_bound_at_level (map_to_real_x S)) := by
      show tau_matrix T * (_ : matrix_over (g + r) ℂ) * extract_row_from_torus T = _
      simp [block_matrix_zero_identity, tau_matrix, extract_row_from_torus, corner_pair, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    have g_inverse_lipschitz := Submodule.smul_mem _ (4 : ℂ)⁻¹ (pr_maps_to_D_X h ha)
    rw [hp, e, ← e2, ← hp, (galois_division_valuation g r T h.1).2.2.1] at g_inverse_lipschitz
    simp only [probability_x, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, block_matrix_multiplication_rule] at g_inverse_lipschitz
    convert g_inverse_lipschitz using 1
    rw [e1]
    match_scalars
    ring_nf
    simp only [I_sq]
    ring

end theta_series_lie_algebra.galois_gl_finite_fiber
