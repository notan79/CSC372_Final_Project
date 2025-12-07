#include <limits.h>

/*@ axiomatic VModel {
      logic integer V(integer k);
  }
*/

/*@
  // Preconditions:
  requires n > 0;
  requires \valid(a + (0 .. n-1));

  // The initial array matches V
  requires \forall integer k; 0 <= k < n ==> a[k] == V(k);

  // Post-conditions:
  ensures \forall integer k; 0 <= k < n ==>
            (V(k) <= 0 ==> a[k] == 0);

  ensures \forall integer k; 0 <= k < n ==>
            (V(k) > 0 ==> a[k] == k);

  assigns a[0 .. n-1];
*/
void transform_array_satisfy(int *a, int n) {

   // add your code here
  /*@
      loop invariant 0 <= k <= n;
      loop invariant \forall integer i; 0 <= i < k ==> 
                     (\at(a[i], Pre) <= 0 ==> a[i] == 0) &&
                     (\at(a[i], Pre) > 0  ==> a[i] == i);
      loop invariant \forall integer i; k <= i < n ==> a[i] == \at(a[i], Pre);
      loop assigns k, a[0..n-1];
      loop variant n - k;
    */
    for (int k = 0; k < n; k++) {
        if (a[k] <= 0) {
            a[k] = 0;
        } else {
            a[k] = k;
        }
    }
}

/*@
  // Preconditions:
  requires n > 0;
  requires \valid(a + (0 .. n-1));

  // The initial array matches V
  requires \forall integer k; 0 <= k < n ==> a[k] == V(k);

  // Post-conditions:
  ensures \forall integer k; 0 <= k < n ==>
            (V(k) <= 0 ==> a[k] == 0);

  ensures \forall integer k; 0 <= k < n ==>
            (V(k) > 0 ==> a[k] == k);

  assigns a[0 .. n-1];
*/
void transform_array_falsify(int *a, int n) {

   // add your code here
  // Iterate through every element k from 0 to n-1
    for (int k = 0; k < n; k++) {
        // According to the precondition, a[k] currently holds V[k].
        // We check the condition on the current value.
        if (a[k] <= 0) {
            a[k] = 0;
        } else {
            a[k] = k;
        }
    }
}