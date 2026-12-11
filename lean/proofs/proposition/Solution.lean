import Target

open Matrix
open scoped BigOperators Matrix

private abbrev Vec := Fin 4 → ℝ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private lemma causal_parallel (w x : Vec) (hw : 0 ≤ mdot w w) (hx : 0 ≤ mdot x x)
    (h : mdot w x = 0) :
    w 0 * x 1 = x 0 * w 1 ∧ w 0 * x 2 = x 0 * w 2 ∧ w 0 * x 3 = x 0 * w 3 := by
  have hw' : w 1^2 + w 2^2 + w 3^2 ≤ w 0^2 := by
    dsimp [mdot] at hw
    nlinarith only [hw]
  have hx' : x 1^2 + x 2^2 + x 3^2 ≤ x 0^2 := by
    dsimp [mdot] at hx
    nlinarith only [hx]
  have hcross := congrArg (fun z : ℝ => w 0 * x 0 * z) h
  dsimp [mdot] at hcross
  have hsq : (w 0*x 1-x 0*w 1)^2 + (w 0*x 2-x 0*w 2)^2 +
      (w 0*x 3-x 0*w 3)^2 ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_left hw' (sq_nonneg (x 0)),
      mul_le_mul_of_nonneg_left hx' (sq_nonneg (w 0)), hcross]
  have zero₁ := sq_nonneg (w 0*x 1-x 0*w 1)
  have zero₂ := sq_nonneg (w 0*x 2-x 0*w 2)
  have zero₃ := sq_nonneg (w 0*x 3-x 0*w 3)
  have e₁ : (w 0*x 1-x 0*w 1)^2 = 0 := by linarith
  have e₂ : (w 0*x 2-x 0*w 2)^2 = 0 := by linarith
  have e₃ : (w 0*x 3-x 0*w 3)^2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (eq_zero_of_pow_eq_zero e₁), sub_eq_zero.mp (eq_zero_of_pow_eq_zero e₂),
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero e₃)⟩

private lemma spacelike_normal {m : ℕ} (e : Fin m → Vec)
    (he : ∀ i, Vplus (e i)) (w : Vec) (hw : w ≠ 0) (ho : ∀ i, mdot w (e i) = 0) :
    ∃ u : Vec, mdot u u < 0 ∧ ∀ i, mdot u (e i) = 0 := by
  by_cases h : mdot w w < 0
  · exact ⟨w, h, ho⟩
  have hw0 : w 0 ≠ 0 := by
    intro hz
    have hnn := le_of_not_gt h
    dsimp [mdot] at hnn
    rw [hz] at hnn
    have h1 : (w 1)^2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
    have h2 : (w 2)^2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
    have h3 : (w 3)^2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
    apply hw
    funext i
    fin_cases i
    · exact hz
    · exact eq_zero_of_pow_eq_zero h1
    · exact eq_zero_of_pow_eq_zero h2
    · exact eq_zero_of_pow_eq_zero h3
  by_cases hxy : w 1 = 0 ∧ w 2 = 0
  · refine ⟨![0,1,0,0], by norm_num [mdot], ?_⟩
    intro i
    have hi := (causal_parallel w (e i) (le_of_not_gt h) (he i).2 (ho i)).1
    rw [hxy.1, mul_zero] at hi
    have hzero := (mul_eq_zero.mp hi).resolve_left hw0
    norm_num [mdot,hzero]
  · refine ⟨![0,w 2,-w 1,0], ?_, ?_⟩
    · simp only [mdot, Matrix.cons_val]
      by_contra! hsign
      apply hxy
      have h1 : w 1^2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
      have h2 : w 2^2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
      exact ⟨eq_zero_of_pow_eq_zero h1,eq_zero_of_pow_eq_zero h2⟩
    · intro i
      obtain ⟨h1,h2,_⟩ := causal_parallel w (e i) (le_of_not_gt h) (he i).2 (ho i)
      apply (mul_eq_zero.mp ?_).resolve_left hw0
      simp only [mdot, Matrix.cons_val]
      linear_combination -w 2 * h1 + w 1 * h2

private abbrev labels {m : ℕ} (e : Fin m → Vec) : Matrix (Fin 4) (Fin m) ℝ :=
  Matrix.of fun j i => e i j

private lemma mdot_matrix (x y : Vec) : x ⬝ᵥ (eta *ᵥ y) = mdot x y := by
  norm_num [eta,mdot,dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_succ]
  ring

private lemma normal_of_kernel {m : ℕ} (e : Fin m → Vec) (w : Vec)
    (h : ((labels e)ᵀ * eta) *ᵥ w = 0) :
    ∀ i, mdot w (e i) = 0 := by
  intro i
  have he := congrFun h i
  rw [← Matrix.mulVec_mulVec] at he
  have h' : (e i) ⬝ᵥ (eta *ᵥ w) = 0 := he
  rw [mdot_matrix] at h'
  unfold mdot at h' ⊢
  linear_combination h'

private lemma normal_of_singular (e : Fin 4 → Vec) (h : detVar e = 0) :
    ∃ w : Vec, w ≠ 0 ∧ ∀ i, mdot w (e i) = 0 := by
  have hdet : ((labels e)ᵀ * eta).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    change detVar e * eta.det = 0
    rw [h, zero_mul]
  obtain ⟨w,hw,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact ⟨w,hw,normal_of_kernel e w hker⟩

private lemma normal_of_few {m : ℕ} (hm : m ≤ 3) (e : Fin m → Vec) :
    ∃ w : Vec, w ≠ 0 ∧ ∀ i, mdot w (e i) = 0 := by
  let E : Fin 4 → Vec := fun i => if h : i.val < m then e ⟨i.val,h⟩ else 0
  have hdet : detVar E = 0 := by
    unfold detVar
    apply Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 4)
    intro i
    have h : ¬ 3 < m := by omega
    simp [E,h]
  obtain ⟨w,hw,ho⟩ := normal_of_singular E hdet
  refine ⟨w,hw,fun i => ?_⟩
  let j : Fin 4 := ⟨i.val, by omega⟩
  simpa [E,j,i.isLt] using ho j

private lemma metric_transpose : etaᵀ = eta := by
  simp [eta]

private lemma metric_squared : eta * eta = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal]
  have hs : (fun i : Fin 4 => (![1,-1,-1,-1] : Vec) i * (![1,-1,-1,-1] : Vec) i)
      = fun _ => (1 : ℝ) := by
    funext i
    fin_cases i <;> norm_num
  rw [hs, Matrix.diagonal_one]

private lemma metric_det : eta.det = -1 := by
  norm_num [eta, Matrix.det_diagonal, Fin.prod_univ_succ]

private lemma mulVec_metric (x : Vec) : eta *ᵥ x = parity x := by
  funext i
  fin_cases i <;> norm_num [eta, parity, Matrix.mulVec_diagonal]

private noncomputable def reflection (w : Vec) : Mat :=
  1 - (2 / mdot w w) • Matrix.vecMulVec w (eta *ᵥ w)

private lemma reflection_preserves (w : Vec) (hw : mdot w w ≠ 0) :
    (reflection w)ᵀ * eta * reflection w = eta := by
  let v := eta *ᵥ w
  let C := Matrix.vecMulVec w v
  let c := 2 / mdot w w
  have ht : Cᵀ * eta = eta * C := by
    have h : w ᵥ* eta = v := by rw [← Matrix.mulVec_transpose, metric_transpose]
    dsimp only [C]
    rw [Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, h]
  have hC : C * C = mdot w w • C := by
    dsimp only [C]
    rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm]
    change Matrix.vecMulVec w ((w ⬝ᵥ (eta *ᵥ w)) • v) = _
    rw [mdot_matrix]
    ext i j
    dsimp [Matrix.vecMulVec]
    ring
  change (1 - c • C)ᵀ * eta * (1 - c • C) = eta
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, ht, Matrix.mul_assoc eta C C, hC, smul_smul]
  match_scalars
  all_goals dsimp only [c]
  all_goals field_simp [hw]
  all_goals ring

private lemma reflection_det (w : Vec) (hw : mdot w w ≠ 0) :
    (reflection w).det = -1 := by
  let A : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ => w i
  let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j => (2 / mdot w w) * (eta *ᵥ w) j
  have hAB : A * B = (2 / mdot w w) • Matrix.vecMulVec w (eta *ᵥ w) := by
    ext i j
    simp [A, B, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_left_comm]
  have hBA : B * A = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [B,A,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change (2 / mdot w w) * ((eta *ᵥ w) ⬝ᵥ w) = 2
    rw [dotProduct_comm, mdot_matrix]
    exact div_mul_cancel₀ _ hw
  rw [reflection, ← hAB, Matrix.det_one_sub_mul_comm, hBA, Matrix.det_fin_one]
  norm_num

private lemma reflection_fixes (w x : Vec) (h : mdot w x = 0) :
    reflection w *ᵥ x = x := by
  rw [reflection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_comm, mdot_matrix]
  rw [show mdot x w = mdot w x by unfold mdot; ring, h]
  simp

private lemma parity_after_reflection (w : Vec) (hw : mdot w w < 0) :
    eta * reflection w ∈ SOplus := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.transpose_mul, metric_transpose]
    calc
      _ = (reflection w)ᵀ * (eta * eta) * eta * reflection w := by noncomm_ring
      _ = _ := by rw [metric_squared, mul_one, reflection_preserves w hw.ne]
  · rw [Matrix.det_mul, metric_det, reflection_det w hw.ne]
    norm_num
  · rw [eta, Matrix.diagonal_mul]
    change (1 : ℝ) * (reflection w) 0 0 > 0
    rw [one_mul]
    have hv : (eta *ᵥ w) 0 = w 0 := by
      rw [mulVec_metric]
      simp [parity]
    simp only [reflection, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, hv, ← pow_two]
    have hc : 2 / mdot w w ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hw.le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (w 0))]

private lemma achiral_of_normal {m : ℕ} (e : Fin m → Vec) (he : ∀ i, Vplus (e i))
    (w : Vec) (hw : w ≠ 0) (h : ∀ i, mdot w (e i) = 0) : ¬ labelledChiral e := by
  obtain ⟨u,hu,horth⟩ := spacelike_normal e he w hw h
  intro hch
  apply hch (eta * reflection u) (parity_after_reflection u hu)
  funext i
  rw [← Matrix.mulVec_mulVec, reflection_fixes u (e i) (horth i), mulVec_metric]
  rfl

private lemma labels_transform {m : ℕ} (e : Fin m → Vec) (A : Mat) :
    labels (fun i => A *ᵥ e i) = A * labels e := by
  ext i j
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · unfold detVar
    fun_prop
  · intro e A hA
    change (labels (fun i => A *ᵥ e i)).det = (labels e).det
    rw [labels_transform, Matrix.det_mul, hA.2.1, one_mul]
  · intro e
    change (labels (fun i => parity (e i))).det = -(labels e).det
    simp_rw [← mulVec_metric, labels_transform, Matrix.det_mul, metric_det, neg_one_mul]
  · intro e he hch hdet
    obtain ⟨w,hw,h⟩ := normal_of_singular e hdet
    exact achiral_of_normal e he w hw h hch
  · intro m hm e he
    obtain ⟨w,hw,h⟩ := normal_of_few hm e
    exact achiral_of_normal e he w hw h
